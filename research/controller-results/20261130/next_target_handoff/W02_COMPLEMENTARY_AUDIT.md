# Complementary audit: color covers under vertex duplication and isolated vertices

## Result and scope

Two ordinary lemmas are complete: independent vertex blow-ups preserve every feasible color-cover size, and adjoining isolated vertices also preserves every feasible color-cover size. Consequently, for \(k\ge2\), a finite triangle-free \(k\)-chromatic graph minimizing \(|V(F)|+\tau(F,k)\) has neither isolated vertices nor distinct false twins.

These are complementary helper results, outside the active exact-target development. They are not an answer to the uniform adjacent-ratio problem. No registered target was claimed, no worker state changed, and no remote mutation was made by this audit. All ten worker identities were occupied at the coordination snapshot, including w02. The parent separately coordinates any Lean implementation and hosted verification. This document itself claims ordinary proofs and the small independent finite computation described below; it claims no new Lean/kernel verdict.

The source definitions and previous ordinary results were read at immutable commits in **tharunekam/open-math-agents**. The five source copies are under sources/w02/, with exact Git blob identities and SHA-256 values in W02_COMPLEMENTARY_AUDIT.json. All copied bytes were checked against those Git blob identities.

## 1. Exact definition being preserved

Let \(G=(V,E)\) be a finite simple graph, \(k,m\in\mathbb N\), and \(I:\operatorname{Fin}(m)\to\mathcal P(V)\). Require each \(I_j\) to be independent. Write \(\operatorname{Cov}_k(G,I)\) for

\[
 \forall c: G.\operatorname{Coloring}(\operatorname{Fin} k),\quad
 \forall a:\operatorname{Fin} k,\quad
 \exists j:\operatorname{Fin} m,\quad
 \forall b:\operatorname{Fin} k,\quad
 b\ne a\Longrightarrow
 \exists x\in I_j,\ c(x)=b.
\]

Thus, for every proper \(k\)-coloring \(c\) and every proposed apex color \(a\), some selected independent set displays every color other than \(a\). It may display \(a\) as well. The family may contain repeated sets: the extension uses an indexed family of clone neighborhoods. No surjectivity of the coloring is assumed.

Define the set of feasible clone counts

\[
 A_k(G)=\{m\in\mathbb N:\exists I:\operatorname{Fin}m\to\mathcal P(V),
       \ (\forall j,\ I_j\text{ independent})\land\operatorname{Cov}_k(G,I)\}.
\]

When this set is nonempty, let \(\tau(G,k)=\min A_k(G)\). The equivalences below concern the entire feasible set, so they do not rely on interpreting the infimum of an empty set or assuming unproved attainment.

This is exactly the condition on the right side of the checked-source theorem **MathFleetColorCover.not_colorable_iff**; independence is the additional condition used for triangle-freeness. The extension has vertices \(V\sqcup(\operatorname{Option}(\operatorname{Fin}m))\), with original edges, clone \(j\) joined to \(I_j\), and an apex joined to all clones. Source S1 also states **chromaticNumber_eq_succ_iff** under \(k>0\) and \(G\) being \(k\)-colorable, and **cliqueFree_three_iff** characterizes the triangle-free case. [S1]

## 2. Independent blow-ups preserve every feasible count

**Lemma.** Let \(G\) be a finite simple graph on \(V\) and \(B\) a finite simple graph on \(W\). Suppose \(q:W\to V\) is surjective and

\[
 B.\operatorname{Adj}(x,y)
 \quad\Longleftrightarrow\quad
 G.\operatorname{Adj}(q(x),q(y))
 \qquad(x,y\in W).
\]

Then, for every \(k,m\in\mathbb N\),

\[
 m\in A_k(B)\quad\Longleftrightarrow\quad m\in A_k(G).
\]

In particular, \(A_k(B)=A_k(G)\), and their minima agree whenever those minima exist.

The adjacency equivalence is essential: each fiber of \(q\) is independent, and edges between two fibers are complete precisely when the corresponding original vertices are adjacent. A graph homomorphism or a retraction by itself is insufficient.

### Proof: lift a cover from \(G\) to \(B\)

Choose a section \(s:V\to W\) of the surjection, so \(q(s(v))=v\) for every \(v\). Given an independent cover \(I_j\) of \(G\), use

\[
 J_j=q^{-1}(I_j).
\]

Each \(J_j\) is independent. If \(x,y\in J_j\) were adjacent in \(B\), then \(q(x),q(y)\in I_j\) would be adjacent in \(G\), contradicting independence.

Now fix an arbitrary proper \(k\)-coloring \(C\) of \(B\) and an apex color \(a\). The function \(c(v)=C(s(v))\) is a proper coloring of \(G\): if \(u,v\) are adjacent in \(G\), the adjacency equivalence and the section identities make \(s(u),s(v)\) adjacent in \(B\).

Apply the cover property of \(I\) to \((c,a)\). It gives an index \(j\) such that, for every \(b\ne a\), some \(v\in I_j\) has \(c(v)=b\). The vertex \(s(v)\) lies in \(q^{-1}(I_j)=J_j\) and has \(C(s(v))=b\). Therefore the same index \(j\) witnesses the cover property for \((C,a)\). The family has the same index type and hence the same number \(m\) of clones.

### Proof: project a cover from \(B\) to \(G\)

Given an independent cover \(J_j\) of \(B\), use

\[
 I_j=q(J_j).
\]

Each \(I_j\) is independent. If adjacent \(u,v\in I_j\) had preimages \(x,y\in J_j\), then the adjacency equivalence would make \(x,y\) adjacent in \(B\), contradicting independence.

Fix a proper \(k\)-coloring \(c\) of \(G\) and an apex color \(a\). Its pullback \(C(x)=c(q(x))\) is proper on \(B\). The cover \(J\) supplies an index \(j\) such that, for every \(b\ne a\), some \(x\in J_j\) has \(C(x)=b\). Then \(q(x)\in I_j\) has \(c(q(x))=b\). This proves the required cover condition in \(G\), again without changing the number of indexed sets. \(\square\)

The proof actually works for arbitrary vertex types with a section; finite graphs are the setting needed for the order/cost application. It does not require \(k>0\). Empty palettes and empty clone families are handled by the displayed quantifiers, without a separate informal convention. The projection direction does not require surjectivity; the lift direction uses it to obtain a section.

## 3. Isolated vertices preserve every feasible count

**Lemma.** Let \(B\) be the disjoint union of a finite simple graph \(G\) on \(V\) and a finite set \(Z\) of isolated vertices. Then

\[
 A_k(B)=A_k(G)\qquad(k\in\mathbb N).
\]

Hence adjoining or removing isolated vertices leaves \(\tau(\,\cdot\,,k)\) unchanged whenever the minimum exists.

### Proof: adjoin isolated vertices

Given an independent cover \(I_j\subseteq V\) of \(G\), use the same sets inside \(B\), containing no new vertices. Restrict any proper coloring of \(B\) to \(V\). Its cover witnesses in the original graph remain valid in \(B\). Independence and the family size are unchanged.

### Proof: remove isolated vertices

Given an independent cover \(J_j\subseteq V\sqcup Z\) of \(B\), use \(I_j=J_j\cap V\). Fix a proper \(k\)-coloring \(c\) of \(G\) and fix the proposed apex color \(a\). Extend \(c\) to a proper coloring \(C\) of \(B\) by giving **every isolated vertex the color \(a\)**.

Apply the cover property of \(J\) to \((C,a)\). Every witness of a required color \(b\ne a\) must lie in \(V\), because all vertices in \(Z\) have color \(a\). Consequently that witness lies in \(J_j\cap V=I_j\). This proves the cover property for the intersection family. Its sets are independent and its index set is unchanged. \(\square\)

The choice of color on the isolated vertices depends on the particular apex color under consideration. That is permitted because the cover statement quantifies over each pair \((c,a)\). Assigning one arbitrary fixed color to all isolates would not justify this argument for all apex colors.

## 4. Consequence for minimum-cost bases

Let \(k\ge2\), and suppose \(F\) minimizes

\[
 |V(F)|+\tau(F,k)
\]

among finite triangle-free graphs with chromatic number exactly \(k\). The minimum cover exists for such a graph: all its open neighborhoods are independent and give a cover by the ordinary full-neighborhood argument already recorded in S3. Thus this statement does not silently assume a numerical value for an empty feasible set.

**There are no isolated vertices in \(F\).** Removing all isolated vertices retains triangle-freeness and chromatic number \(k\), since \(k\ge2\). Section 3 preserves the cover minimum. If any vertex was removed, the cost strictly decreases, contradicting minimality.

**There are no distinct false twins in \(F\).** Suppose \(u\ne v\) have equal open neighborhoods. They are nonadjacent: otherwise \(v\in N(u)=N(v)\) would be a loop. Delete \(v\), and map it to \(u\), fixing every other vertex. This gives a surjection from \(F\) to the induced graph \(F-v\) with the exact adjacency equivalence of Section 2. It preserves feasible cover counts. It also preserves chromatic number: a coloring of \(F-v\) extends by assigning \(v\) the color of \(u\), while restriction gives the reverse inequality. The induced graph remains triangle-free. The cost decreases by one, a contradiction.

The chromatic-number claim for independent blow-ups also follows directly from the section and projection used above: each graph's proper coloring pulls back to the other. Triangle-freeness is preserved because any triangle in a blow-up projects to three distinct, pairwise adjacent original vertices.

The minimizer statement is conditional on a minimizer in the stated class; it does not itself formalize the finite recurrence or prove global minimum attainment. It is a useful search restriction once that existing ordinary framework is formalized. The \(k\ge2\) condition is necessary for the isolated-vertex conclusion: every nonempty 1-chromatic graph is edgeless.

## 5. A strict-domination counterexample, independently checked

It would be incorrect to weaken the exact adjacency condition to an ordinary retraction or to deletion of a vertex whose neighborhood is merely contained in another's. The existing construction in S3 gives a concrete counterexample, and this audit independently checks the part needed here.

Let \(G\) have vertices \(0,\ldots,10\) and edges

\[
\begin{aligned}
 &(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),\\
 &(2,3),(2,6),(2,8),(3,4),(3,7),(3,9),(4,5),\\
 &(4,8),(5,10),(6,10),(7,10),(8,10),(9,10).
\end{aligned}
\]

This is the Mycielski graph of the five-cycle. Let \(F\) have vertices \(0,\ldots,11\) and these twenty edges together with

\[
 (5,11),\quad(7,11).
\]

This is the complete, explicit edge list for the 12-vertex example. Both graphs are triangle-free and 4-chromatic. The new vertex is strictly dominated:

\[
 N_F(11)=\{5,7\}\subsetneq\{0,2,5,7\}=N_F(1).
\]

Mapping \(11\) to \(1\) and fixing the old vertices is a graph retraction \(F\to G\), but fails the adjacency equivalence of Section 2.

The following nine independent sets give a cover of \(F\):

| Set | Vertices |
|---|---|
| 1 | 0, 2, 5, 7 |
| 2 | 0, 3, 5, 8 |
| 3 | 2, 4, 7, 9 |
| 4 | 5, 6, 7, 8, 9 |
| 5 | 1, 3, 6, 8, 11 |
| 6 | 1, 4, 6, 9, 11 |
| 7 | 0, 2, 10, 11 |
| 8 | 0, 3, 10, 11 |
| 9 | 2, 4, 10, 11 |

The independent checker enumerates all 1,254 proper 4-colorings of \(F\) up to color permutation, and checks all four choices of apex color for each. Every one of the 5,016 requirements is hit by the displayed family. Canonical colorings use restricted-growth labels, giving one representative of every color-permutation orbit. The cover condition is invariant under a common permutation of all palette labels, so checking these representatives and all apex colors checks all proper colorings. Therefore \(\tau(F,4)\le9\).

For \(G\), the checker enumerates all sixteen maximal independent sets. It checks the three color/apex requirements copied from S3:

| Proper color tuple on vertices 0 through 10 | Apex color | All eligible maximal independent sets |
|---|---:|---|
| 0,1,2,0,1,3,1,3,0,1,2 | 1 | {0,2,5,7} |
| 0,1,2,0,1,0,1,2,0,1,3 | 1 | {0,2,10} |
| 0,1,0,1,2,0,2,0,1,2,3 | 3 | {3,5,6,8} or {5,6,7,8,9} |

Rotating each of the first two rows through the five-cycle gives ten requirements, each with a unique eligible maximal independent set, and all ten forced sets are distinct. Neither choice for the third row is among the ten. Any cover can first be enlarged to maximal independent sets without losing coverage or increasing its number of members. It must therefore have at least eleven members. The eleven original open neighborhoods are independently checked to cover all 520 canonical proper 4-colorings and all apex colors, giving the matching upper bound.

The checker also verifies no proper 3-coloring of \(G\), verifies the displayed graphs are triangle-free, and exhibits proper 4-colorings by enumeration. Since \(G\) is an induced subgraph of \(F\), these checks establish their chromatic numbers as four.

Thus the independently verified conclusion is exactly

\[
 \boxed{\tau(F,4)\le9<11=\tau(G,4).}
\]

No exact value \(\tau(F,4)=9\) is claimed by this audit. That stronger assertion occurs in the prior source, but the additional exhaustive minimum-cover search is not rerun here.

Reproduce the independent finite check from this directory:

    python3 verify_w02_domination_audit.py

The script uses only Python's standard library. Its structured output is W02_DOMINATION_CHECK.json. This is ordinary finite computation, not a Lean certificate or proof of the open asymptotic claim.

## 6. Existing w02 continuation and why this is complementary

S1 contains nineteen helper theorem declarations through exact-minimum extraction. S2 records the next formal step as **full_neighborhood_extension**, followed by nonemptiness/attainment of minimum covers and the two directions of the finite recurrence. S3 already contains the ordinary full-neighborhood recoloring proof and ordinary recurrence argument. Repeating those arguments would not supply an additional mathematical result.

The two invariance lemmas above are not stated in S1 or the four continuation/ordinary analysis documents read for this audit. This is a scoped repository observation, not a claim of global mathematical novelty. Their use is concrete: reduce the finite minimum-cost base search by removing isolated vertices and exact false twins; the strict-domination counterexample prevents an invalid stronger reduction.

The uniform bound needed by **Erdos1013.erdos_1013.parts.ii.R2.H2** remains unresolved. Neither the finite recurrence, the invariance results, nor the 12-vertex example supplies the required family of nearly minimum-order bases with sublinear clone cost for all sufficiently large chromatic numbers.

## Immutable sources

- **S1 — checked helper source:** [ColorCoverExactMinimum.lean](https://github.com/tharunekam/open-math-agents/blob/6da8ace79d098f3a0f1305c2bdd533a93901227b/research/math-fleet/workers/w02/runs/20261130T051825Z/color-cover/ColorCoverExactMinimum.lean). Git blob **bf8df4708fb2b379458a2e062a80432a29af78ae**; SHA-256 **d2f938656c0f4f355a9ca512c64949e9e5011037b76790ee746f0d485e288282**. Source declarations inspected; historical recorded kernel evidence not independently rerun by this agent.
- **S2 — continuation:** [NEXT.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T051825Z/NEXT.md). Git blob **ef8bc6d9f9674ca2217ead8d180b9533b0fa907b**.
- **S3 — ordinary cover recurrence and explicit example:** [COLOR_COVER.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md). Git blob **40d0dc94456d688dfce1dee5e89c11d1c29eaa78**.
- **S4 — existing incidence and excess bounds:** [COVER_EXCESS.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/COVER_EXCESS.md). Git blob **50e4612ed2127ac27e5079f79e802e6a0f68218b**.
- **S5 — existing asymptotic scope:** [DENSITY_OF_SMALL_OVERHEAD.md](https://github.com/tharunekam/open-math-agents/blob/719c3fae0a23c0bd40618690a619f258349210d5/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/cover_bounds/DENSITY_OF_SMALL_OVERHEAD.md). Git blob **2b967c1987abe44c52de839ac9d5ef3d030ed6f4**.

