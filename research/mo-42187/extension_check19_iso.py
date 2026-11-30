"""Independent checks for the order-19 isomorphism-quotiented census."""

import json
from pathlib import Path

from crosscheck import direct_tree_count, rotation_planar
from verify import graph, planar, tree_count


if __name__ == "__main__":
    rows = json.loads(Path("extension-results-19-iso.json").read_text())
    expected = {
        13: (16_555, 18_400),
        14: (25_645, 27_735),
        15: (70_135, 76_305),
        16: (105_600, 114_075),
        17: (287_600, 312_000),
        18: (421_875, 455_625),
    }
    for row in rows:
        n = row["order"]
        pair = (row["minimum"]["planar"][0], row["minimum"]["nonplanar"][0])
        if n in expected:
            assert pair == expected[n]
        for kind in ("planar", "nonplanar"):
            value, _name, pairs = row["minimum"][kind]
            candidate = graph(n, pairs)
            assert tree_count(candidate) == value
            assert direct_tree_count(candidate) == value
            expected_planarity = kind == "planar"
            assert planar(candidate) == expected_planarity
            assert rotation_planar(candidate) == expected_planarity
        print(n, pair, "independently verified", flush=True)

    final = rows[-1]
    for kind in ("planar", "nonplanar"):
        value = final["minimum"][kind][0]
        winners = [row for row in final["classified"] if row[0] == value and row[1] == kind]
        assert len(winners) == 1
        print(kind, value, "one isomorphism class", flush=True)

    Path("extension-results-19-summary.json").write_text(
        json.dumps(
            {
                "orders": [
                    {
                        "order": row["order"],
                        "threshold": row["threshold"],
                        "counts": row["counts"],
                        "eligible_labelled_count": row["eligible_labelled_count"],
                        "eligible_isomorphism_classes": row["eligible_isomorphism_classes"],
                        "minimum": row["minimum"],
                    }
                    for row in rows
                ]
            },
            indent=2,
        ) + "\n"
    )
