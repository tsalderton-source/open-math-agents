# Order-19 extension

The exhaustive Dawes-generation calculation now covers order 19. Among all simple
3-connected graphs on 19 vertices, the minimum spanning-tree count is **1,154,400**.
The minimiser is planar and unique up to isomorphism. The minimum among nonplanar
graphs is **1,252,800**, also attained by one isomorphism class.

The final order-19 scan evaluated 1,627,776 D1 constructions and 7,886,775 D2
constructions from exact isomorphism-class representatives. D3 is excluded before
expansion because its proved factor gives

`3 * 421,875 = 1,265,625 > 1,252,800`.

## Completeness of the parent bands

The nonplanar witness cutoff requires every order-18 parent through
`1,252,800 / 2 = 626,400` for D1 and every order-17 parent through
`1,252,800 / 3 = 417,600` for D2. The calculation regenerated those bands from
the complete published catalogue using these sufficient intermediate cutoffs:

- order 13 through 46,400;
- order 14 through 69,600;
- order 15 through 139,200;
- order 16 through 208,800;
- order 17 through 417,600;
- order 18 through 626,400.

At every intermediate order the earlier minima were reproduced unchanged:
16,555/18,400 at order 13, 25,645/27,735 at order 14, 70,135/76,305 at order 15,
105,600/114,075 at order 16, 287,600/312,000 at order 17, and
421,875/455,625 at order 18.

Between stages, one representative of each exact isomorphism class is retained.
Dawes operations commute with vertex relabelling, so this loses no child class. A
color-refinement key only forms comparison buckets; every discarded graph passes a
full adjacency-preserving backtracking isomorphism test against a retained
representative.

The retained labelled candidates and exact isomorphism classes were:

| Order | Labelled candidates | Isomorphism classes |
|---:|---:|---:|
| 13 | 278,447 | 38,810 |
| 14 | 227,193 | 19,208 |
| 15 | 344,023 | 17,720 |
| 16 | 71,899 | 3,488 |
| 17 | 386,777 | 24,267 |
| 18 | 64,968 | 3,768 |
| 19 | 3,835 | 230 |

The supergraph comparison is strict:

`19 * 1,154,400 > 17 * 1,252,800`.

Thus the effective-resistance argument in the main research note excludes proper
spanning enlargements of the edge-minimal parents from improving the nonplanar
minimum.

## Independent checks

For the planar and nonplanar winners, and for the reproduced minima at orders 13
through 18:

- fraction-free matrix-tree elimination and direct spanning-tree enumeration agree;
- induced nonseparating-cycle planarity and independent rotation-system enumeration
  agree;
- exact isomorphism classification gives one winner class of each kind at order 19.

The full result is computational mathematics outside Lean. It extends the finite
part of `mo-42187.R1`; it does not solve the unrestricted MathOverflow question.
Any counterexample must now have at least 20 vertices and contain a triangular-prism
minor.

## Reproduce

From `research/mo-42187` on this branch:

```sh
python3 -m pip install networkx
python3 fetch_data.py
python3 extend17_iso.py
python3 extend19_iso.py
python3 extension_check19_iso.py
```

`extension-results-19-summary.json` records all cutoffs, operation counts and the
witness edge lists. The larger classified output is generated locally as
`extension-results-19-iso.json` and is intentionally not committed.
