# Order-15 extension

The exhaustive Dawes-generation calculation now covers order 15. Among all simple
3-connected graphs on 15 vertices, the minimum spanning-tree count is **70,135**.
The minimiser is planar and unique up to isomorphism. The minimum among nonplanar
graphs is **76,305**, also attained by one isomorphism class.

The complete order-15 generation evaluated 1,106,784 D1 constructions and
3,481,370 D2 constructions. D3 is excluded before expansion because its proved
factor of at least 3 gives `3 * 25,645 = 76,935 > 76,305`.

## Completeness of the cutoffs

The order-15 cutoff is the nonplanar witness, 76,305. The proved Dawes factors
therefore require all order-14 parents through `floor(76,305 / 2) = 38,152` for
D1 and all order-13 parents through `floor(76,305 / 3) = 25,435` for D2. The
calculation first regenerated exactly those enlarged parent lists from the complete
published catalogue. It retained 18,323 distinct order-13 graphs and 4,392 distinct
order-14 graphs before carrying out the order-15 expansion. The order-13 and
order-14 minima were reproduced unchanged.

The supergraph comparison also remains strict:

`15 * 70,135 > 13 * 76,305`.

Thus any proper spanning enlargement of an edge-minimal parent has more spanning
trees than the order-15 nonplanar minimum, by the effective-resistance bound in the
main research note.

## Independent checks

The labelled generation produced 510 copies of the planar winner and 603 copies of
the nonplanar winner. Direct adjacency-preserving bijections place each family in one
isomorphism class. For one representative of each class:

- fraction-free matrix-tree elimination and direct spanning-tree enumeration agree;
- induced nonseparating-cycle planarity and independent rotation-system enumeration
  agree;
- the counts are respectively 70,135 and 76,305.

The full result is computational mathematics outside Lean. It extends the finite
part of `mo-42187.R1`; it does not solve the unrestricted MathOverflow question.
Any counterexample must now have at least 16 vertices and contain a triangular-prism
minor.

## Reproduce

From `research/mo-42187` on this branch:

```sh
python3 -m pip install networkx
python3 fetch_data.py
python3 extend15_parallel.py
python3 extension_check15.py
```

`extension-results-15-summary.json` records the cutoffs, operation counts and the
two witness edge lists. The full 36 MB classified output is generated locally as
`extension-results-15.json` and is intentionally not committed.
