# Order-17 extension

The exhaustive Dawes-generation calculation now covers order 17. Among all simple
3-connected graphs on 17 vertices, the minimum spanning-tree count is **287,600**.
The minimiser is planar and unique up to isomorphism. The minimum among nonplanar
graphs is **312,000**, also attained by one isomorphism class.

The final order-17 scan evaluated 341,040 D1 constructions and 1,543,300 D2
constructions from exact isomorphism-class representatives. D3 is excluded before
expansion because its proved factor gives

`3 * 105,600 = 316,800 > 316,480`,

where 316,480 was the initial nonplanar-witness cutoff.

## Completeness of the parent bands

The witness cutoff requires every order-16 parent through
`floor(316,480 / 2) = 158,240` for D1 and every order-15 parent through
`floor(316,480 / 3) = 105,493` for D2. The calculation regenerated those bands
from the complete published catalogue, with the necessary intermediate cutoffs:

- order 13 through 35,164;
- order 14 through 52,746;
- order 15 through 105,493;
- order 16 through 158,240.

At every intermediate order the earlier minima were reproduced unchanged:
16,555/18,400 at order 13, 25,645/27,735 at order 14, 70,135/76,305 at order 15,
and 105,600/114,075 at order 16.

Between stages, the calculation retains one graph from each exact isomorphism
class. This is complete because Dawes operations commute with vertex relabelling:
every operation on an isomorphic copy has an isomorphic operation on the retained
representative. A four-round color-refinement key is used only to form comparison
buckets. A graph is discarded only after the full adjacency-preserving backtracking
test proves it is isomorphic to a retained representative, so hash collisions cannot
remove a class.

The retained labelled candidates and exact isomorphism classes were:

| Order | Labelled candidates | Isomorphism classes |
|---:|---:|---:|
| 13 | 43,913 | 3,739 |
| 14 | 18,245 | 1,341 |
| 15 | 103,427 | 6,100 |
| 16 | 19,228 | 1,015 |
| 17 | 5,297 | 376 |

The supergraph comparison is strict:

`17 * 287,600 > 15 * 312,000`.

Thus the effective-resistance argument in the main research note excludes proper
spanning enlargements of the edge-minimal parents from improving the nonplanar
minimum.

## Independent checks

For the planar and nonplanar winners, and for the minima reproduced at orders 13
through 16:

- fraction-free matrix-tree elimination and direct spanning-tree enumeration agree;
- induced nonseparating-cycle planarity and independent rotation-system enumeration
  agree;
- exact isomorphism classification gives one winner class of each kind at order 17.

The full result is computational mathematics outside Lean. It extends the finite
part of `mo-42187.R1`; it does not solve the unrestricted MathOverflow question.
Any counterexample must now have at least 18 vertices and contain a triangular-prism
minor.

## Reproduce

From `research/mo-42187` on this branch:

```sh
python3 -m pip install networkx
python3 fetch_data.py
python3 extend17_iso.py
python3 extension_check17_iso.py
```

`extension-results-17-summary.json` records all cutoffs, operation counts and the
witness edge lists. The larger classified output is generated locally as
`extension-results-17-iso.json` and is intentionally not committed.
