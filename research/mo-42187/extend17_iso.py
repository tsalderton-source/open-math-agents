"""Order-17 Dawes census with exact isomorphism quotienting between stages."""

import json
import multiprocessing as mp
from pathlib import Path

import networkx as nx

from extend import catalogue, extensions, tree_count
from extension_check import isomorphic
from verify import edges


OPS = (("D1", 1, 2), ("D2", 2, 3), ("D3", 1, 3))


def wl_key(g, rounds=4):
    """Isomorphism-invariant color-refinement key; collisions are checked exactly."""
    colors = [row.bit_count() for row in g]
    history = []
    for _ in range(rounds):
        signatures = []
        for v, row in enumerate(g):
            near = [colors[w] for w in range(len(g)) if row >> w & 1]
            signatures.append((colors[v], tuple(sorted(near))))
        history.append(tuple(sorted(signatures)))
        palette = {sig: i for i, sig in enumerate(sorted(set(signatures)))}
        colors = [palette[sig] for sig in signatures]
    return tuple(history)


def fast_planar(g):
    h = nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from(edges(g))
    return nx.check_planarity(h, counterexample=False)[0]


def scan_parent(task):
    op, score, name, parent, cap, factor = task
    count = 0
    kept = {}
    for index, child in enumerate(extensions(parent, op), 1):
        count += 1
        value = tree_count(child)
        assert value >= factor * score
        if value <= cap:
            kept.setdefault(child, (value, f"{op} {name} {index}"))
    return op, count, [(child, value, name) for child, (value, name) in kept.items()]


def quotient(rows):
    buckets = {}
    representatives = []
    for child, value, name in rows:
        key = (value, wl_key(child))
        bucket = buckets.setdefault(key, [])
        if any(isomorphic(child, old) for old in bucket):
            continue
        bucket.append(child)
        representatives.append((value, name, child))
    representatives.sort()
    return representatives


def study_order(pool, n, cap, parents, lower):
    tasks = []
    counts = {op: 0 for op, _, _ in OPS}
    for op, drop, factor in OPS:
        order = n - drop
        if factor * lower[order] > cap:
            continue
        for score, name, parent in parents[order]:
            if factor * score > cap:
                break
            tasks.append((op, score, name, parent, cap, factor))

    raw = []
    for op, count, rows in pool.imap_unordered(scan_parent, tasks, chunksize=8):
        counts[op] += count
        raw.extend(rows)
    ordered = quotient(raw)

    best = {}
    classified = []
    for value, name, child in ordered:
        if len(best) == 2 and value > max(row[0] for row in best.values()):
            break
        kind = "planar" if fast_planar(child) else "nonplanar"
        best.setdefault(kind, (value, name, edges(child)))
        classified.append((value, kind, name, edges(child)))
    assert len(best) == 2
    assert best["planar"][0] < best["nonplanar"][0]
    assert n * best["planar"][0] > (n - 2) * best["nonplanar"][0]
    return best, classified, counts, ordered, len(raw)


if __name__ == "__main__":
    parents = {
        n: sorted((tree_count(g), name, g) for name, g in graphs)
        for n, graphs in catalogue().items()
        if n in [11, 12]
    }
    lower = {n: graphs[0][0] for n, graphs in parents.items()}
    output = []
    stages = [(13, 35_164), (14, 52_746), (15, 105_493),
              (16, 158_240), (17, 316_480)]
    with mp.Pool(8) as pool:
        for n, cap in stages:
            best, classified, counts, ordered, raw_count = study_order(
                pool, n, cap, parents, lower
            )
            lower[n] = min(row[0] for row in best.values())
            parents[n] = ordered
            output.append(
                {
                    "order": n,
                    "threshold": cap,
                    "minimum": best,
                    "counts": counts,
                    "eligible_labelled_count": raw_count,
                    "eligible_isomorphism_classes": len(ordered),
                    "classified": classified,
                }
            )
            print(n, {kind: row[0] for kind, row in best.items()}, counts,
                  "labelled", raw_count, "classes", len(ordered),
                  "classified", len(classified), flush=True)

    Path("extension-results-17-iso.json").write_text(json.dumps(output, indent=2) + "\n")
