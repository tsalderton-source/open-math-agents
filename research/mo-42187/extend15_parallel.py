"""Parallel bounded Dawes generation through order 15."""

import json
import multiprocessing as mp
from pathlib import Path

import networkx as nx

from extend import catalogue, extensions, planar, tree_count
from verify import edges


OPS = (("D1", 1, 2), ("D2", 2, 3), ("D3", 1, 3))


def fast_planar(graph):
    candidate = nx.Graph()
    candidate.add_nodes_from(range(len(graph)))
    candidate.add_edges_from(edges(graph))
    return nx.check_planarity(candidate, counterexample=False)[0]


def scan_parent(task):
    op, score, name, graph, cap, factor = task
    count = 0
    kept = {}
    for index, child in enumerate(extensions(graph, op), 1):
        count += 1
        value = tree_count(child)
        assert value >= factor * score
        if value <= cap:
            kept.setdefault(child, (value, f"{op} {name} {index}"))
    return op, count, list(kept.items())


def study_order(pool, n, cap, parents, lower):
    tasks = []
    counts = {op: 0 for op, _, _ in OPS}
    for op, drop, factor in OPS:
        order = n - drop
        if factor * lower[order] > cap:
            continue
        for score, name, graph in parents[order]:
            if factor * score > cap:
                break
            tasks.append((op, score, name, graph, cap, factor))

    eligible = {}
    for op, count, rows in pool.imap_unordered(scan_parent, tasks, chunksize=8):
        counts[op] += count
        for graph, row in rows:
            eligible.setdefault(graph, row)

    ordered = sorted((value, name, graph) for graph, (value, name) in eligible.items())
    best = {}
    classified = []
    for value, name, graph in ordered:
        if len(best) == 2 and value > max(row[0] for row in best.values()):
            break
        kind = "planar" if fast_planar(graph) else "nonplanar"
        best.setdefault(kind, (value, name, edges(graph)))
        classified.append((value, kind, name, edges(graph)))
    assert len(best) == 2
    assert best["planar"][0] < best["nonplanar"][0]
    assert n * best["planar"][0] > (n - 2) * best["nonplanar"][0]
    return best, classified, counts, ordered


if __name__ == "__main__":
    parents = {
        n: sorted((tree_count(graph), name, graph) for name, graph in graphs)
        for n, graphs in catalogue().items()
        if n in [11, 12]
    }
    lower = {n: graphs[0][0] for n, graphs in parents.items()}
    output = []
    with mp.Pool(8) as pool:
        for n, cap in [(13, 25_435), (14, 38_152), (15, 76_305)]:
            best, classified, counts, ordered = study_order(pool, n, cap, parents, lower)
            lower[n] = min(row[0] for row in best.values())
            parents[n] = ordered
            output.append(
                {
                    "order": n,
                    "threshold": cap,
                    "minimum": best,
                    "counts": counts,
                    "classified": classified,
                    "eligible_count": len(ordered),
                }
            )
            print(
                n,
                {kind: row[0] for kind, row in best.items()},
                counts,
                "eligible",
                len(ordered),
                "close",
                len(classified),
                flush=True,
            )
    Path("extension-results-15.json").write_text(json.dumps(output, indent=2) + "\n")
