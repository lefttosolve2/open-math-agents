# The existing marked bounds do not contradict the numerical K=58 endpoint

## Result and boundary

There is a nonnegative integer solution of the **explicit numerical relaxation below** with 37 apices, K=58, all 58 dense fibers saturated, and every triangle-component or four-cycle marked quantity equal to zero. It satisfies the exact scalar shadow identities, the retained graph-slack identity, both unreduced K=58 clique-block bounds, the original H3 scalar hypotheses, and the reviewed conic and marked-energy inequalities. The adjacent script checks 95 equalities and inequalities using integers and rational numbers, and computes the relevant counts on five individual abstract fan shapes.

This is a limitation of the stated collection of inequalities. It is **not** a GP37 configuration, a counterexample to the registered H3, or a global coloring of triples. No family of bad four-sets, simultaneous labeled decomposition of the 37 fan graphs, or collection of actual link graphs is constructed. In particular, the geometric and combinatorial compatibility omitted by the relaxation could still rule out this vector.

The conclusion is nevertheless exact: no valid consequence of just the explicitly listed numerical constraints can assert that their feasible set is empty. Tightening a marked upper cap whose right-hand side remains nonnegative at this vector cannot remove it, because the marked quantities vanish on it. For example, every inequality P≤cW with c≥0 still holds. A new constraint must detect information not retained by those scalar counts, or force a positive marked quantity.

## 1. The scalar point

Use the retained definitions: A is the ordered shared-chord collision count; d is the number of bad four-sets; x=d22 and y=d4; E1 is the ordered shared-apex energy; delta is the chord deficit; F is the radius-fiber packing slack; H is the shadow slack; Phi is the exact graph slack. C counts fan four-cycle components and B=4C. The marks W,P are those in the reviewed six-cycle packet, and P4 is the four-cycle cross energy.

| Count | Assigned value |
|---|---:|
| Number of points / apices | 37 |
| K, dense apex-radius pairs | 58 |
| F, delta, x, y | 0, 0, 0, 0 |
| C, B, W, P, P4 | 0, 0, 0, 0, 0 |
| A | 22644 |
| d | 11322 |
| E1 | 305190 |
| H | 1429 |
| Phi | 21978 |
| Hull vertex count used in the scalar inequality | 3 |
| N4, unordered pairs with four-point union | 11322 |
| N5, unordered pairs with five-point union | 129951 |

The exact collision identities hold:

\[
A+\delta=22644,\qquad A=2d+2x+10y,
\qquad E_1=4N_4+2N_5.
\]

The uniform formal chord profile has seventeen doubletons and one singleton on each of the 666 chords. It has 35 third vertices per chord and gives A=666·34. The word “formal” matters: the profile is not assigned to a consistent common coloring of all triples.

## 2. Exact shadow moments, with integral histograms

For a triple Q let n_Q be the number of bad four-sets extending Q. The formal histogram assigns

\[
\#\{Q:n_Q=5\}=1332,\qquad
\#\{Q:n_Q=6\}=6438,
\]

and zero to every other extension degree. Let M_j denote the number of five-sets with exactly j bad four-faces. Set

\[
(M_0,M_1,M_2,M_3,M_4,M_5)
=(107656,316116,5,1085,930,10105).
\]

These numbers satisfy all three exact containment moments:

\[
\begin{aligned}
\sum_Q1&=7770, &\sum_Qn_Q&=45288=4d,\\
\sum_jM_j&=435897, &\sum_jjM_j&=373626=33d,\\
\sum_Q\binom{n_Q}{2}&=109890
& &=\sum_j\binom j2M_j.
\end{aligned}
\]

Thus, with the retained definitions,

\[
g=\sum_Q(6-n_Q)=1332,\quad
U=\sum_Q\frac{(n_Q-5)(n_Q-6)}2=0,
\]

\[
V=3M_2+4M_3+3M_4=7145=5H,
\qquad H=M_0+25d-389277=1429.
\]

The total induced-path count appearing in the pair links is assigned its exact histogram value

\[
T=3M_2+6M_3+6M_4=12105.
\]

These are compatible integer moments, not a claim that a four-uniform hypergraph realizes the histograms. That additional realization problem is deliberately outside this relaxation.

## 3. The unreduced block bounds also pass

Assign the total order of the selected clique blocks to be S=7595 and the earlier K7-component count to be 1085. Then S=7·1085. Because the extension histogram is supported at 5 and 6, all the positive-part high-degree terms in GP_SHADOW_K57 and GP_SHADOW_K58 vanish.

The two separate K=58 block bounds, before the published averaging step, are both attained:

\[
\begin{aligned}
S&=\frac7{36}(28M_4+12M_3)=7595,\\
S&=7(M_3+2x)=7595.
\end{aligned}
\]

The link cover has positive slack:

\[
23310\le3g+T+S=23696.
\]

Likewise the K=57 charge gives 36·1085=12M3+28M4. These checks prevent the relaxation argument from relying only on the much weaker final endpoint inequality. The intermediate block counts remain formal aggregate variables; actual link graphs are not supplied.

## 4. Fan shapes respecting the exact Phi identity

The packing and graph-slack counts can be obtained from the following inventory of individual abstract graphs. Sixteen apices use the k=1 profile and twenty-one use the k=2 profile. At an apex with profile k, list these fibers:

| Individual fan shape | Number of copies |
|---|---:|
| A cycle of length 36 | k |
| A cycle of length 12 | 49−3k |
| Six disjoint paths, each with two edges | 2 |
| A cycle of length 6 together with three disjoint two-edge paths | 1 |
| Three disjoint two-edge paths | 1 |

Every listed individual graph embeds on 36 vertices and has maximum degree two. The fibers other than the dense cycles have 12 or 6 edges. No listed graph has a triangle or four-cycle component. The script emits a labeled edge list for each shape and directly computes adjacency and common-neighbor counts.

For either k, the inventory has 630 edges, 612 fan vertices of degree two, and 36 fan vertices of degree one, counted over its fibers. There are eighteen two-edge path components. In the graph whose vertices are fan edges and whose adjacency means sharing an endpoint, these paths contribute 36 degree-one vertices. The remaining components are cycles of length at least six. Hence there are no triangle flags or double-common-neighbor flags, and the exact source partition gives

\[
\Phi_a=630-36=594.
\]

The ordered adjacency mass is 1224, the ordered two-step mass is 1188, and the exact source degree identity reads

\[
1224+594=630+1188.
\]

This is why using only cycles plus matchings would be wrong for this vector: that different inventory would have Phi_a=630 and fail the intended slack calculation. The paths above are essential, and their counts are verified directly.

The two profiles have energies

\[
E_{1,a}=6894+864k=
\begin{cases}7758,&k=1,\\8622,&k=2.\end{cases}
\]

Summing gives K=16+2·21=58, E1=305190, Phi=21978, and degree-two fan mass 37·612=22644=A. The thin fiber masses are 12 except for one mass-6 fiber at every apex. Their loss is 36 per apex, exactly the packing normalization, so F=0.

The clean-pair capacities in the two source graphs are respectively 2673 and 3105. A compatible scalar allocation of M0 clean-five witnesses to apices is one count 2356, fifteen counts 2673, and twenty-one counts 3105. Their sum is 107656. This checks the retained vertex inequality at each formal apex, without asserting that the assigned witnesses are actual five-subsets.

**Only individual shapes and aggregate counts are realized here.** Copies may be relabeled, but the note does not supply relabelings that partition every pair at an apex, or agreement among the three apex views of a triple. No Euclidean coordinates are supplied. The missing simultaneous compatibility is a possible source of the needed contradiction.

## 5. Original and later budgets

The registered H3 scalar conditions hold:

\[
\begin{aligned}
23310+21\delta&\le50112,\\
38\cdot3&\le222+\delta,\\
778554&\le46d+E_1=826002,\\
E_1+18\delta&\le803862.
\end{aligned}
\]

Twenty-one formal apices have two distinct dense fibers. Every dense fiber has 36 edges, so the endpoint requirement of at least 42 saturated fibers is also satisfied.

The strongest retained vertex/conic budget relevant to this vector has slack 634:

\[
2M_0+4A+\Phi=327866\le328500=E_1+23310,
\]

or, equivalently,

\[
46620+2H=49478\le50112=864K.
\]

The retained K=58 endpoint has left side zero:

\[
9x+400\delta+4792y+22F=0\le18882.
\]

All the conic upper bounds pass, including B≤132x, B≤8x+3V/8, B≤48x+M3/5, and B≤47x+M3/7, because B=x=0. The mixed-conic budget also passes. The exact pair-shadow and K=58 block inequalities were checked above, and the script additionally checks the K=57 mixed bound and the earlier arbitrary-family shadow refinement.

At W=P=P4=C=0 the new marked inequalities reduce to 0≤0, including W≤choose(y,2), P≤32W, and the four-cycle cross-energy bounds. The upper multiplicity estimate P≤4N4+4N5 also holds. The general C4 cluster inequalities are vacuous when no four-cycle component exists.

Finally, no-rainbow collision coverage is compatible at the level of counts:

\[
435897\le33N_4+N_5=503577,\qquad M_0\le N_5.
\]

No-rainbow status itself is not realized by these inequalities. It is represented only through the listed necessary aggregate consequences.

## 6. Exact logical consequence and next task

Let R be the finite system checked in the certificate, with the aggregate graph inventories and all displayed nonnegative integer variables. This note supplies a point of R. Therefore R is consistent. No nonnegative linear combination, integrality argument, or other sound logical manipulation of R alone can derive a contradiction.

In particular, tightening an upper bound on W, P, C, or P4 cannot exclude this zero-mark point if its right-hand side remains nonnegative there. This covers coefficient improvements in P≤cW with c≥0 and the analogous existing component-count caps. A new upper inequality with a negative right-hand side at this vector could exclude it, but would encode an additional compatibility condition. A useful next inequality must either force a positive marked pattern, constrain the long-cycle/path profiles, strengthen the shadow/link conditions beyond these moments, or use a common global radius coloring or Euclidean realizability. This conclusion does not exclude proofs that use those omitted structures.

The certificate does not identify 634 as a universal required improvement. It is merely the slack of the retained budget at this one point. It also does not assert that the K=58 branch exhausts the registered H3; larger K remain possible in the present research reductions.

## 7. Sources, reproduction, and review status

Pinned ordinary sources at repository commit 4a70269a65ca7e854b93d099f917d0bc956a30c7:

- `research/erdos827-continuation/round2/h1/PACKING_RESIDUAL.md`, equations (1)–(4), (10)–(13), (19), (22), and section 9.
- `research/erdos827-continuation/round3/shadow/GP_SHADOW_K57.md`, equations (2)–(5).
- `research/erdos827-continuation/round3/shadow/GP_SHADOW_K58.md`, equations (2)–(6).
- `research/erdos827-continuation/round3/shadow/K58_ENDPOINT.md`, equation (1).
- `research/erdos827-continuation/round3/geometry/CONIC_INCIDENCE.md`, equation (1).
- `research/erdos827-continuation/round3/geometry/MIXED_FIVE_FLAG_BUDGET.md`, equations (1), (5).

The exact Phi identities are `W08SourceGraphSlack.source_phi_partition` and `source_degree_identity` in the inspected proof source `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean`, SHA256 94847a3396857c8dd25836ae58933955716cc44aea6869284f3af98cf81c837b. The registered H3 and the two earlier reviewed marked packets are separately pinned in the adjacent source manifest. All those files are unchanged.

Run:

```sh
python verify_zero_mark_relaxation.py
```

The script uses only Python's standard library. It recomputes every rational check and the graph-shape counts and compares the result with the emitted JSON certificate. The current result is an author-checked numerical feasibility certificate; no independent review, Lean elaboration, or official theorem acceptance is claimed for this note.
