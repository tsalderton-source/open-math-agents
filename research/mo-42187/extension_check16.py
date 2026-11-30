"""Independent checks for the order-16 Dawes winners."""

import json
from pathlib import Path

from crosscheck import direct_tree_count, rotation_planar
from extension_check import isomorphic
from verify import graph, planar, tree_count


if __name__ == "__main__":
    rows = json.loads(Path("extension-results-16.json").read_text())
    row = next(item for item in rows if item["order"] == 16)

    summary = {}
    for kind in ("planar", "nonplanar"):
        value = row["minimum"][kind][0]
        winners = [
            graph(16, pairs)
            for candidate_value, candidate_kind, _, pairs in row["classified"]
            if candidate_value == value and candidate_kind == kind
        ]
        reference = winners[0]
        assert all(isomorphic(reference, candidate) for candidate in winners)
        assert tree_count(reference) == value
        assert direct_tree_count(reference) == value
        expected_planarity = kind == "planar"
        assert planar(reference) == expected_planarity
        assert rotation_planar(reference) == expected_planarity
        summary[kind] = {
            "value": value,
            "labelled_winners": len(winners),
            "one_isomorphism_class": True,
            "edges": row["minimum"][kind][2],
        }
        print(kind, value, len(winners),
              "labelled winners, one isomorphism class, independently verified",
              flush=True)

    Path("extension-results-16-summary.json").write_text(
        json.dumps(
            {
                "order": 16,
                "threshold": row["threshold"],
                "counts": row["counts"],
                "eligible_count": row["eligible_count"],
                "minimum": summary,
            },
            indent=2,
        ) + "\n"
    )
