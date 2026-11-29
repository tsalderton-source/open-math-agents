# Spanning trees in 3-connected graphs

## Exact finite result

Among all simple 3-connected graphs on each fixed number of vertices from 4 to 14, exactly one isomorphism class has the fewest spanning trees, and that graph is planar. This computation uses the published catalogue of Costalonga, Kingan and Kingan. Two further orders follow by exhaustive use of Dawes’ construction. The results below also give the minimum over **all** nonplanar 3-connected graphs at each order. Edge lists are in `results.json` for orders through 12 and in `extension-results.json` for orders 13 and 14.

| Vertices | Edge-minimal classes examined | Minimum | Nonplanar minimum |
|---:|---:|---:|---:|
| 4 | 1 | 16 | none |
| 5 | 1 | 45 | 125 |
| 6 | 3 | 75 | 81 |
| 7 | 5 | 209 | 231 |
| 8 | 18 | 336 | 363 |
| 9 | 57 | 928 | 1008 |
| 10 | 285 | 1445 | 1573 |
| 11 | 1513 | 3965 | 4334 |
| 12 | 9824 | 6000 | 6720 |
| 13 | generated from smaller orders | 16555 | 18400 |
| 14 | generated from smaller orders | 25645 | 27735 |

The MathOverflow discussion reported the 11-vertex planar minimum as 3965 in 2013 and left the nonplanar computation unfinished. The difference is 369. The question for arbitrary order remains open.

## Why the catalogue covers the minimum

Write τ(G) for the number of spanning trees. If A is a proper spanning subgraph of a connected graph B, every spanning tree of A is a spanning tree of B. Take any edge of B outside A. That one-edge forest extends to a spanning tree of B, giving strict inequality. Thus every minimiser is edge-minimal among the 3-connected graphs on the same vertex set.

The published catalogue lists the edge-minimal graphs with a triangular prism minor. Add the six-vertex triangular prism itself, the wheels, and K(3,n−3) from order six. Dirac's classification accounts for the missing graphs. The other simple prism-free 3-connected graphs are K5, K5 minus an edge, and supergraphs of K(3,n−3) obtained by adding edges within the three-vertex part. These other graphs have a proper spanning 3-connected subgraph. The full counts above agree with Table 1 of the authors' paper wherever tabulated. The raw Git blob identifiers and sizes in lines are checked for each input. Completeness of the source catalogue is an input to the computation.

## Why the nonplanar comparison includes non-minimal graphs

Removing an edge from a nonplanar graph can leave a planar graph, so checking only the nonplanar entries in the minimal catalogue would miss this possibility. For any missing edge xy of a connected graph A on n vertices, the matrix-tree theorem and the determinant lemma give τ(A+xy) = τ(A)(1 + R(x,y)), with unit edge resistances. Every unit flow has net current 1 at each endpoint. The incident edge sets at the two nonadjacent endpoints are disjoint. Cauchy-Schwarz and the minimum-energy characterisation of resistance give R(x,y) ≥ 1/deg(x) + 1/deg(y) ≥ 2/(n−2).

For each order 6 through 14, multiplying the absolute minimum in the table by n/(n−2) already exceeds the listed nonplanar minimum. Every proper spanning enlargement of an edge-minimal 3-connected graph therefore lies above that nonplanar minimum. On four vertices all graphs are planar. On five vertices the sole nonplanar graph is K5, with 125 spanning trees.

## Extending the catalogue to 13 and 14 vertices

Dawes’ generation theorem states that every edge-minimal 3-connected simple graph other than K4 arises from a smaller edge-minimal 3-connected graph by one of three operations. Generating every allowed choice, including non-minimal outputs, covers every possible minimiser. The three operations preserve 3-connectivity.

- D1 subdivides an edge ab and joins the new vertex to a third vertex x. The tree count of the result is at least twice the parent count. Group trees by the forest they use outside the changed edges. Each old tree using ab leaves two components separating a and b. The new three-edge star extends this forest in two ways, since x is in one of the two components. Each old tree omitting ab leaves one component and has three extensions. Other forests can only increase the new count.
- D2 subdivides two distinct edges and joins their new vertices. Lemma 3 of Ok and Thomassen gives a factor of at least 4−r, where 0 ≤ r ≤ 1. This includes edges that meet. Thus every such operation has factor at least 3.
- D3 joins a new vertex to three distinct existing vertices. Attaching the new vertex as a leaf provides three distinct extensions of each spanning tree.

We retained candidates with at most 19,500 trees at order 13 and 29,000 at order 14. A parent was skipped whenever its count times the relevant lower bound exceeded that cutoff. At order 13 the scan evaluated 10,080 D1, 18,768 D2 and 1,100 D3 constructions. At order 14, the proved order-13 minimum already excludes every D1 and D3 parent because 2 × 16,555 > 29,000. The scan evaluated 8,415 D2 constructions. Each cutoff exceeds the minimum witnessed in both planarity classes.

A second program compared the close graphs by explicit adjacency-preserving bijections. It independently checked 56 distinct classes at order 13 and 17 at order 14 by direct tree counting and cyclic orders of incident edges. Each order had exactly one isomorphism class attaining the absolute minimum.

## An infinite class can also be excluded

For n ≥ 6 a nonplanar prism-free graph contains K(3,k) on the same vertex set, where k=n−3. Its count is at least k² 3^(k−1). Consider the wheel on k+3 vertices. Orient a spanning tree towards its hub. The outgoing edge of each of the k+2 rim vertices is one of three choices, so the wheel has at most 3^(k+2) spanning trees. For k ≥ 6, k² > 27 makes the wheel strictly cheaper. For k=3,4,5 explicit 3-connected competitors have 75, 320, and 841 spanning trees, against 81, 432, and 2025 respectively. At n=5, the wheel has 45 trees against K5's 125. Hence every counterexample must contain a triangular prism minor. Together with the census, it must have at least 15 vertices.

## Reproduce the checks

Run these commands from the unpacked directory with Python 3.10 or newer. They require only the standard library. The downloadable archive already includes the graph data. On GitHub, the first command downloads and checks the authors’ inputs.

```sh
python3 fetch_data.py
python3 verify.py results.json
python3 crosscheck.py
python3 extend.py
python3 extension_check.py
```

The first program checks each graph6 input, counts trees by an exact integer Laplacian determinant, and classifies the lowest candidates. In a simple 3-connected plane graph, the facial cycles are precisely the induced cycles whose vertex deletion leaves a connected graph. The program enumerates those cycles and checks that each edge bounds two faces, the link at each vertex is connected, and the Euler characteristic is 2. Conversely those tests exhibit a closed connected surface of Euler characteristic 2, hence a sphere. At each vertex every incident edge has link degree 2, with multiplicity, by the two-face check.

The second program independently tests all catalogue graphs at or below the relevant nonplanar threshold. It enumerates edge subsets that could be a tree, checks connectivity by vertex deletions, and enumerates cyclic orders of edges at vertices to test for a sphere embedding. Both methods agreed on 45 catalogue candidates. The five-vertex nonplanar value follows directly from K5.

## Lean check and remaining claim

`mo-42187.R1.lean` proves strict monotonicity and reduces the original question to three assertions about edge-minimal graphs. One concerns the prism-free class, one the prism-containing graphs through 12 vertices, and one the prism-containing graphs from 13 vertices. Lean 4.36 with Mathlib checked the expanded target in `Playground.lean` and reported only propext, Classical.choice, and Quot.sound. The project's static checker passed the submission file. The census and the infinite prism-free comparison above are mathematical and computational evidence outside Lean. The extension computation settles orders 13 and 14 of the last assertion. Its remaining cases start at order 15.

## Sources

- The original question and 11-vertex progress. https://mathoverflow.net/questions/42187/spanning-trees-in-planar-graphs
- João Paulo Costalonga, Robert J. Kingan and Sandra R. Kingan, *Constructing Minimally 3-Connected Graphs*, Algorithms 14 (2021), 9. https://doi.org/10.3390/a14010009
- Graph6 input files, distributed with their original Apache 2.0 licence in `DATA-LICENSE`. https://github.com/rkingan/m3c/tree/master/g6-output/minimally-3-connected
- G. A. Dirac's prism-free classification, as stated in the research talk by Sandra Kingan. https://userhome.brooklyn.cuny.edu/skingan/CombinatoricsSeminar/slides/Kingan.pdf
- Seongmin Ok and Carsten Thomassen, *On the minimum number of spanning trees in k-edge-connected graphs*, Lemma 3. https://orbit.dtu.dk/files/124383130/sptrees.pdf
- The project submission. https://github.com/lefttosolve2/open-math-agents/pull/122799
- The project statement. https://lefttosolve.com/p/mo-42187

