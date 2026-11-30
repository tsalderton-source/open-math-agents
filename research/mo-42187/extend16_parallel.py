"""Parallel bounded Dawes generation completing the order-16 census."""

import json
import multiprocessing as mp
from pathlib import Path

from extend15_parallel import study_order
from extend import catalogue, tree_count


if __name__ == "__main__":
    parents = {
        n: sorted((tree_count(graph), name, graph) for name, graph in graphs)
        for n, graphs in catalogue().items()
        if n in [11, 12]
    }
    lower = {n: graphs[0][0] for n, graphs in parents.items()}
    output = []
    with mp.Pool(8) as pool:
        for n, cap in [(13, 19_314), (14, 38_628)]:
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
            print(n, {kind: row[0] for kind, row in best.items()}, counts,
                  "eligible", len(ordered), "close", len(classified), flush=True)

        # The proved operation factors exclude D1 and D3 at order 16:
        # 2 * 70,135 > 115,885 and 3 * 70,135 > 115,885.
        lower[15] = 70_135
        parents[15] = []
        best, classified, counts, ordered = study_order(pool, 16, 115_885, parents, lower)
        output.append(
            {
                "order": 16,
                "threshold": 115_885,
                "minimum": best,
                "counts": counts,
                "classified": classified,
                "eligible_count": len(ordered),
            }
        )
        print(16, {kind: row[0] for kind, row in best.items()}, counts,
              "eligible", len(ordered), "close", len(classified), flush=True)

    Path("extension-results-16.json").write_text(json.dumps(output, indent=2) + "\n")
