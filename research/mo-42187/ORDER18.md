# Order-18 extension

The exhaustive Dawes-generation calculation now covers order 18. Among all simple
3-connected graphs on 18 vertices, the minimum spanning-tree count is **421,875**.
The minimiser is planar and unique up to isomorphism. The minimum among nonplanar
graphs is **455,625**, also attained by one isomorphism class.

The final order-18 scan evaluated 233,220 D2 constructions from exact
isomorphism-class representatives. D1 and D3 are excluded before expansion by the
proved Dawes factors:

`2 * 287,600 = 575,200 > 455,625`

and

`3 * 287,600 = 862,800 > 455,625`.

## Completeness of the parent bands

Only D2 can produce an order-18 graph below the nonplanar witness cutoff. Therefore
every order-16 parent through `455,625 / 3 = 151,875` is required. The calculation
regenerated that band from the complete published catalogue, using the conservative
intermediate cutoffs 25,435, 50,625, 76,305 and 151,875 at orders 13 through 16.
The order-15 cutoff is widened slightly beyond the minimum needed for D1 so the
known nonplanar minimum is also present as a regression witness.

At every intermediate order the earlier minima were reproduced unchanged:
16,555/18,400 at order 13, 25,645/27,735 at order 14, 70,135/76,305 at order 15,
and 105,600/114,075 at order 16.

Between stages, the calculation retains one graph from each exact isomorphism
class. Dawes operations commute with vertex relabelling, so operations on discarded
isomorphic copies produce no new child class. A color-refinement key only forms
comparison buckets; every discarded graph passes a full adjacency-preserving
backtracking isomorphism test against a retained representative.

The retained labelled candidates and exact isomorphism classes were:

| Order | Labelled candidates | Isomorphism classes |
|---:|---:|---:|
| 13 | 18,373 | 988 |
| 14 | 13,084 | 787 |
| 15 | 1,902 | 144 |
| 16 | 15,536 | 845 |
| 18 | 251 | 16 |

The supergraph comparison is strict:

`18 * 421,875 > 16 * 455,625`.

Thus the effective-resistance argument in the main research note excludes proper
spanning enlargements of the edge-minimal parents from improving the nonplanar
minimum.

## Independent checks

For the planar and nonplanar winners, and for the reproduced minima at orders 13
through 16:

- fraction-free matrix-tree elimination and direct spanning-tree enumeration agree;
- induced nonseparating-cycle planarity and independent rotation-system enumeration
  agree;
- exact isomorphism classification gives one winner class of each kind at order 18.

The full result is computational mathematics outside Lean. It extends the finite
part of `mo-42187.R1`; it does not solve the unrestricted MathOverflow question.
Any counterexample must now have at least 19 vertices and contain a triangular-prism
minor.

## Reproduce

From `research/mo-42187` on this branch:

```sh
python3 -m pip install networkx
python3 fetch_data.py
python3 extend17_iso.py
python3 extend18_iso.py
python3 extension_check18_iso.py
```

`extension-results-18-summary.json` records all cutoffs, operation counts and the
witness edge lists. The larger classified output is generated locally as
`extension-results-18-iso.json` and is intentionally not committed.
