"""Order-18 Dawes census using exact isomorphism-class representatives."""

import json
import multiprocessing as mp
from pathlib import Path

from extend import catalogue, tree_count
from extend17_iso import study_order


if __name__ == "__main__":
    parents = {
        n: sorted((tree_count(g), name, g) for name, g in graphs)
        for n, graphs in catalogue().items()
        if n in [11, 12]
    }
    lower = {n: graphs[0][0] for n, graphs in parents.items()}
    output = []
    stages = [(13, 25_435), (14, 50_625), (15, 76_305), (16, 151_875)]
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

        # D1 and D3 are excluded at order 18 by the order-17 minimum:
        # 2 * 287,600 > 455,625 and 3 * 287,600 > 455,625.
        lower[17] = 287_600
        parents[17] = []
        n, cap = 18, 455_625
        best, classified, counts, ordered, raw_count = study_order(
            pool, n, cap, parents, lower
        )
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

    Path("extension-results-18-iso.json").write_text(json.dumps(output, indent=2) + "\n")
