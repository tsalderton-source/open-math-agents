# Order-16 extension

The exhaustive Dawes-generation calculation now covers order 16. Among all simple
3-connected graphs on 16 vertices, the minimum spanning-tree count is **105,600**.
The minimiser is planar and unique up to isomorphism. The minimum among nonplanar
graphs is **114,075**, also attained by one isomorphism class.

The order-16 generation evaluated 998,760 D2 constructions and retained 9,989
distinct graphs through the initial nonplanar-witness cutoff of 115,885. D1 and D3
are excluded before expansion by the proved Dawes factors:

`2 * 70,135 = 140,270 > 115,885`

and

`3 * 70,135 = 210,405 > 115,885`.

## Completeness of the cutoffs

Only D2 can produce an order-16 graph below the witness cutoff, so every order-14
parent through `floor(115,885 / 3) = 38,628` is required. The calculation regenerated
that parent list from the complete published catalogue. For completeness it first
generated every order-13 parent through 19,314. The intermediate scans reproduced
the previous minima unchanged:

- order 13: planar 16,555 and nonplanar 18,400, with 1,686 retained graphs;
- order 14: planar 25,645 and nonplanar 27,735, with 4,756 retained graphs.

The order-13 scan evaluated 9,900 D1, 18,768 D2 and 1,100 D3 constructions. The
order-14 scan evaluated 370,920 D1 and 53,865 D2 constructions; D3 was excluded by
its factor bound. These enlarged intermediate cutoffs cover every parent that can
lead to an order-16 graph at or below 115,885.

The supergraph comparison is again strict:

`16 * 105,600 > 14 * 114,075`.

Thus the effective-resistance argument in the main research note excludes proper
spanning enlargements of the edge-minimal parents from improving the nonplanar
minimum.

## Independent checks

The labelled generation produced 396 copies of the planar winner and 126 copies of
the nonplanar winner. Direct adjacency-preserving bijections place each family in
one isomorphism class. For one representative of each class:

- fraction-free matrix-tree elimination and direct spanning-tree enumeration agree;
- induced nonseparating-cycle planarity and independent rotation-system enumeration
  agree;
- the counts are respectively 105,600 and 114,075.

The full result is computational mathematics outside Lean. It extends the finite
part of `mo-42187.R1`; it does not solve the unrestricted MathOverflow question.
Any counterexample must now have at least 17 vertices and contain a triangular-prism
minor.

## Reproduce

From `research/mo-42187` on this branch:

```sh
python3 -m pip install networkx
python3 fetch_data.py
python3 extend16_parallel.py
python3 extension_check16.py
```

`extension-results-16-summary.json` records the operation counts and both witness
edge lists. The full classified output is generated locally as
`extension-results-16.json` and is intentionally not committed.
