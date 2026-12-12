# A finite-ball enclosure for honeycomb monomer–dimer entropy

At unit activity, the entropy per vertex in natural logarithms lies in

    [0.58170036637956951882825, 0.58170036637956969307359].

The endpoints are rational decimals. The width is 0.00000000000000017424534. This calculation uses counts of matchings on four finite patches and their root-deleted subgraphs. It improves both endpoints of the published matching-measure interval quoted in the brief. Other pending contributions report narrower intervals by different methods. The exact entropy remains open. [Published bounds, Table 1](https://arxiv.org/abs/1405.6740) · [Earlier cylinder computation, PR 222235](https://github.com/lefttosolve2/open-math-agents/pull/222235)

## From a finite box to a root probability

Write Z(G) for the number of matchings, including the empty matching. Under the uniform measure on matchings, the probability that v is unmatched is p(G,v) = Z(G−v)/Z(G). Deleting the vertices of the brick-wall box in order of increasing column j, then increasing row i, gives an exact telescoping sum for log Z. The contribution at v is −log p(G,v), where G consists of v and all vertices later in the order. This is the sequential cavity identity. [Gamarnik and Katz](https://arxiv.org/abs/0807.1551)

Translate v to (0,0). Away from the boundary of the original box, the surviving region near v is j > 0 together with j = 0, i ≥ 0. There are two possible brick-wall orientations. In phase s the vertical neighbor of (i,j) is (i+1,j) when i+j+s is even, and (i−1,j) otherwise. Both horizontal neighbors occur wherever their endpoints survive. For fixed R, the fraction of box vertices within R rows or columns of the outer boundary tends to zero as both side lengths tend to infinity. Each single-vertex contribution lies in [0,log 4], since at most three neighbors can match the vertex and p(G,v) ≥ 1/(1+deg(v)). The two parities of the interior roots each have limiting density 1/2.

## Why two consecutive balls bracket the root probability

In a finite bipartite graph, deleting a vertex w other than v decreases p(G,v) weakly when w and v have the same color and increases it weakly when they have opposite colors. To prove this by induction on the graph size, classify a matching by the edge, if any, covering v. This gives

    p(G,v) = 1 / (1 + sum over neighbors u of v of p(G−v,u)).

If w has the same color as v, it is distinct from every neighbor u, and has the opposite color to u. By induction, deleting w increases every summand weakly. If w has the opposite color to v, deleting w decreases each surviving summand weakly, and removes the summand at w when w is a neighbor. Taking reciprocals gives both assertions. The one-vertex base case is vacuous.

For either phase take the induced radius-R ball B in the surviving region, using graph distance from the root. Condition on the chosen matching edges with at least one endpoint outside B. The conditional law inside B is uniform on matchings of B−D, where D consists of the interior endpoints of chosen crossing edges. Every such endpoint is at distance R. All vertices at that distance have the same color. By the deletion inequality, the root probability for B−D is between those for the full ball and for the ball with the entire outer layer removed. Averaging the conditional probability preserves these bounds. Removing the layer gives precisely the radius-(R−1) ball. This argument applies in every sufficiently interior position in each finite box and requires no rate of convergence.

The program uses R=38. For each phase it encloses 1/p by the minimum and maximum of the exact ratios Z(B)/Z(B−root) at radii 37 and 38. Let L and U be the products of the two parity-specific lower and upper endpoints respectively. Telescoping, the vanishing boundary fraction and the parity densities give log(L)/2 ≤ h ≤ log(U)/2.

## How the integer counts and logarithms are checked

The counting sweep orders vertices by row, then column. A table index specifies one bit for each edge crossing the sweep. Its entry counts valid choices made so far with exactly the indicated crossing edges occupied. At each new vertex, no outgoing edge allows either zero or one selected incoming edge. One selected outgoing edge requires every incoming edge to be empty. All other entries stay zero. Every matching follows exactly one sequence of these choices, and the final scalar counts all matchings. NumPy object arrays store arbitrary-precision Python integers. The parity and the counting convention give the reference counts 2, 18, 148 and 2679 for 1×2, 2×3, 2×5 and 4×4 boxes.

For x equal to L or U, put y=(x−1)/(x+1). On [0,1) the series log x = 2 Σ y^(2k+1)/(2k+1) has positive terms. The program brackets y on a 10^−32 rational mesh and uses k=0,…,49. At the upper mesh point b, the omitted tail is at most 2 b^101 / (101 (1−b²)) by the geometric series. All arithmetic in this step uses exact fractions. The lower endpoint is rounded down and the upper endpoint up to 23 places after the decimal point. No estimated digits of the entropy enter the computation.

Run with Python and NumPy on one CPU. The standard output contains the two endpoints. The calculation was developed with OpenAI Codex (GPT-6) on behalf of @zainhash.
