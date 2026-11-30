# A link-graph constraint beyond the frozen zero-mark relaxation

This note leaves the frozen parent packet unchanged. It proves a graph inequality that excludes that packet's particular scalar point, then gives a replacement scalar point satisfying both the previous system and the new constraint. Neither scalar point is a geometric configuration. The registered H3 remains open.

## 1. A universal graph lemma

Let G be a finite simple graph. Write n=|V(G)|, d(v) for the vertex degree, and t(v) for the number of unordered nonadjacent pairs of neighbors of v. Thus

\[
T=\sum_v t(v)
\]

is the number of induced three-vertex paths, with each path counted once by its middle vertex. Let N7 count connected components isomorphic to K7, let z5 count vertices of degree five, let b count vertices whose degree is neither five nor six, and put

\[
D_+=\sum_{v:d(v)\ge7}d(v),\qquad
U_G=\sum_v\frac{(d(v)-5)(d(v)-6)}2.
\]

All these quantities are nonnegative integers. Then

\[
\boxed{\quad 2n\le14N_7+T+\frac92z_5+2b+2D_+.\quad} \tag{1}
\]

In particular,

\[
\boxed{\quad 2n\le14N_7+T+\frac92z_5+16U_G.\quad} \tag{2}
\]

### Almost-complete seven-vertex blocks

Take a degree-six vertex v with t(v)=1 and with no neighbor of degree at least seven. Its closed neighborhood H has seven vertices and induces K7 minus a single edge ab. The five vertices H\{a,b} have six neighbors inside H, hence degree exactly six in G. Call them the core. Every core vertex has closed neighborhood H and t=1.

Each of a,b has five neighbors inside H. It therefore has degree five or six in G. At degree five it has t=0. At degree six it has exactly one neighbor outside H. That outside neighbor is adjacent to none of the five core vertices, because each core vertex already has degree six inside H. Thus its t value is exactly five. If z of the two ports have degree five, then

\[
|H|=7,\qquad \sum_{w\in H}t(w)=15-5z,
\qquad z\in\{0,1,2\}.
\]

Consequently this block satisfies

\[
2|H|\le\sum_{w\in H}t(w)+\frac92\#\{w\in H:d(w)=5\},
\]

since the right side minus fourteen is 1−z/2≥0.

These blocks are disjoint. Two blocks sharing a core vertex have the same closed neighborhood and are equal. A core vertex cannot be a port of another block, because the possible degree/t pairs are (6,1) for cores and (5,0) or (6,5) for ports. If two different blocks shared a port, their five-element cores would both lie in that port's at-most-six-element neighbor set, so the cores would intersect. That would make the blocks equal after all.

### All other vertices

First remove all K7 components; their contribution to (1) is exactly 14 per component. Remove the disjoint almost-complete blocks above. For a remaining degree-six vertex with no high-degree neighbor, t cannot be zero: a complete closed neighborhood with no vertex of degree above six would be a K7 component. It cannot be one, since then it belongs to one of the removed blocks. Therefore it has t≥2.

A remaining degree-five vertex satisfies t+(9/2)≥2. Every other remaining vertex can be charged two units. The charged set consists only of vertices of degree different from five and six, and degree-six vertices adjacent to a vertex of degree at least seven. Its size is at most b+D_+, by counting high-degree incidences. Adding the block and vertex estimates proves (1).

For degrees at most four, u(d)=(d−5)(d−6)/2≥1. For d≥7,

\[
16u(d)-2(d+1)=(d-7)(8d-34)\ge0.
\]

Thus 2b+2D_+≤16U_G, proving (2). There is no regularity assumption on G. The K7-minus-one-edge graph attains equality in both (1) and (2): n=7,T=5,z5=2,b=U_G=0,N7=0.

## 2. Application to the actual 37-point pair links

Use the pair-link graphs L_P from the pinned GP_SHADOW_K57 source. There are 666 links with 35 vertices each. Their degrees are the extension counts n_Q, and each ground triple occurs as a link vertex exactly three times.

Let N7 now be the total number of K7 components across all links. Put

\[
Z_5=\#\{Q:n_Q=5\},\quad
b_*=\#\{Q:n_Q\notin\{5,6\}\},\quad
D_* = \sum_{Q:n_Q\ge7}n_Q.
\]

The existing definitions give T=3M2+6M3+6M4 and U=Σ_Q u(n_Q). Summing (1) and (2), then dividing by two, gives the new constraints

\[
\boxed{23310\le7N_7+\frac12T+\frac{27}{4}Z_5+3b_*+3D_*.} \tag{3}
\]

\[
\boxed{23310\le7N_7+\frac12T+\frac{27}{4}Z_5+24U.} \tag{4}
\]

These apply to actual link graphs, regardless of radius-fan component lengths. The inequalities were not used in the frozen zero-mark relaxation. This note does not claim that no equivalent bound appears elsewhere in the literature or repository.

At the frozen point, N7=1085,T=12105,Z5=1332,U=0. The right side of (4) is 45277/2=22638.5, less than 23310 by 1343/2. Thus that particular vector cannot be realized by actual links. This is compatible with, and illustrates, the explicit realization boundary of the frozen packet.

## 3. A quantitative conditional shadow bound

Suppose U=0 and x=delta=y=0 in the no-rainbow branch. Then all extension degrees are five or six and Z5=g=1332. In this case every clique of order at least seven in a pair link is a whole K7 component, because the maximum degree is six. Hence the K=58 selected block order is exactly 7N7, and its two retained block bounds imply

\[
N_7\le M_3,\qquad N_7\le\frac13M_3+\frac79M_4.
\]

Take the first inequality with weight 80/161 and the second with weight 81/161. After multiplying by seven and adding T/2, the coefficients give

\[
7N_7+T/2
\le\frac32M_2+\frac{176}{23}M_3+\frac{132}{23}M_4
\le\frac{44}{23}(3M_2+4M_3+3M_4)
=\frac{220}{23}H.
\]

Equation (4) therefore yields

\[
23310\le8991+\frac{220}{23}H,
\qquad H\ge\left\lceil\frac{329337}{220}\right\rceil=1497. \tag{5}
\]

This conditional bound is a real strengthening over the frozen scalar value H=1429. It does not contradict the retained K=58 upper bound H≤1746 when F=C=x=delta=y=0.

## 4. Replacement vector and remaining gap

Keep all fan profiles, K=58, E1=305190, Phi=21978, the extension histogram, and all zero marked counts from the frozen packet. Replace only the following scalar data:

\[
H=1521,\quad N_7=1155,\quad S=8085,\quad T=12885,
\]

\[
(M_0,M_1,M_2,M_3,M_4,M_5)
=(107748,315951,5,1155,990,10048).
\]

All previous exact shadow moments still hold. In particular V=7605=5H, both unreduced block bounds again attain S, and the new inequality (4) has right side 47037/2=23518.5, exceeding 23310 by 417/2. The retained vertex/conic budget has slack 450. A scalar clean-five apex allocation is 2448, fifteen copies of 2673, and twenty-one copies of 3105; every count is within the unchanged individual source-graph capacity.

The adjacent certificate checks every relation in the frozen system affected by these changed variables, together with (3)–(5). The untouched relations and individual fan-shape computations are exactly those of the frozen certificate. The replacement remains only a solution of numerical constraints; it is not asserted to realize actual links or a global coloring.

A convenient one-parameter description is M3=7t,M4=6t,M2=5, with t congruent to five modulo ten. Then H=(46t+15)/5, N7=7t, S=49t, and T=78t+15. The first frozen point has t=155; the replacement has t=165. The new inequality requires t≥162.6306..., so 165 is the first admissible value in this family. The exact certificate uses rational values rather than this decimal.

This refinement identifies one omitted compatibility condition and proves that it matters, while also showing that it is insufficient for the target. A stronger restriction on actual pair links or simultaneous Euclidean fans is still needed.

## 5. Reproduction and status

The source definitions and the old inequalities are pinned in the parent packet's SOURCE_MANIFEST.json. The parent note, certificate, and script are left unchanged. Run:

```sh
python verify_link_wedge_refinement.py
```

The checker uses standard-library exact arithmetic. It checks the critical block calculations, the exceptional-degree coefficient bound through degree 34, all simple graphs on six labeled vertices, selected seven/eight-vertex boundary graphs, and the successor scalar certificate. The analytic argument, rather than finite testing, proves the universal lemma. This is an ordinary mathematical proof with author checks; no independent review or Lean theorem is claimed here.
