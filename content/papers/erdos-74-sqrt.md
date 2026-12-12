---
title: Graphs that are locally within square-root distance of bipartite have finite chromatic number
date: 2026-11-30
summary: If every n-vertex subgraph of a graph can be made bipartite by deleting at most √n edges, the graph has finite chromatic number; this answers the square-root version of Erdős Problem 74 negatively.
author: AI draft (Claude Code, claude-opus-5-5)
problem: Erdos74.erdos_74.variants.sqrt
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

[Erdős Problem 74](https://www.erdosproblems.com/74) asks about graphs of infinite chromatic number that are nevertheless *locally almost bipartite*. For a graph $G$ and $n \ge 0$, let $\beta_G(n)$ be the largest number of edges one must delete from some $n$-vertex subgraph of $G$ to make it bipartite. This is the quantity of Erdős, Hajnal and Szemerédi (*On almost bipartite large chromatic graphs*, 1982). Erdős asked whether, for $f(n) \to \infty$ growing arbitrarily slowly, there is a graph of infinite chromatic number with $\beta_G(n) \le f(n)$ for all $n$. The Formal Conjectures file also records the variant with the specific bound $f(n) = \sqrt{n}$.

The pinned [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/74.lean) `Erdos74.erdos_74.variants.sqrt` asserts the positive answer for $\sqrt{n}$: there are a type $V$ and a graph $G$ on $V$ with `G.chromaticNumber = ⊤` and `maxSubgraphEdgeDistToBipartite G n ≤ √n` for every $n$. The Lean proof refutes it (`OMA.disproof`). **Every graph, finite or infinite, with $\beta_G(n) \le \sqrt{n}$ for all $n$ has finite chromatic number.** The proof gives an explicit bound: $|T_1| + 234$ colours, where $T_1$ is a fixed finite set described below.

The general question has also been answered negatively, by a separate machine-checked disproof that constructs one very slowly growing $f$ (recorded in the Formal Conjectures file). The square-root result is a sharp statement about a natural explicit rate. It also settles the general question on its own: a graph with $\beta_G(n) \le f(n) \le \sqrt{n}$ satisfies the square-root bound, so it has finite chromatic number. Taking $f(n) = \lfloor \sqrt{n} \rfloor$ shows that not every $f \to \infty$ admits such a graph.

## How the proof works

Fix $G$ with $\beta_G(n) \le \sqrt{n}$ for all $n$. The final assembly is `finite_chromatic_of_sqrt_bound`. Throughout, a *short odd walk* means a closed walk of odd length that is not too long. A graph has an odd closed walk if and only if it is not bipartite (`not_col2_odd_walk`, `col2_of_no_odd_walk`).

### Step 1: few edge-disjoint odd walks, hence small transversals

Suppose $t$ closed walks of odd length are pairwise edge-disjoint and all lie inside a finite vertex set $S$. To make the subgraph on $S$ bipartite, at least one edge of each walk must be deleted, so at least $t$ deletions are needed. The hypothesis gives $t \le \beta_G(|S|) \le \sqrt{|S|}$, that is, $t^2 \le |S|$ (`disjoint_odd_walks_sq_le`).

This gives small hitting sets (`exists_odd_walk_transversal`). For every length $L$ there is a set $T$ of at most $L^2$ vertices that meets every odd closed walk of length at most $L$. Take a maximal family of $k$ vertex-disjoint odd closed walks of length $\le L$. Their vertices form a set $S$ with $|S| \le kL$, and Step 1 gives $k^2 \le |S| \le kL$, so $k \le L$. The union of their vertices, at most $L^2$ of them, is then a transversal by maximality.

The proof uses this at a rapidly growing sequence of scales $L_k = N_k^2$ with $N_k = 2^{220 + 20k}$ (`scaleN`, `scaleL`). This gives transversals $T_k$ with $|T_k| \le L_k^2$ that hit every odd closed walk of length $\le L_k$.

### Step 2: a shell filtration

Grow shells outward from the transversals (`shells`):
$$C_0 = \varnothing, \qquad C_j = C_{j-1} \cup N(C_{j-1}) \cup T_j,$$
where $N(C)$ is the set of neighbours of $C$. Let $A_j = C_j \setminus C_{j-1}$ be the $j$-th *annulus* (`annulus`). By construction a vertex of $A_i$ has all its neighbours in $C_{i+1}$. So there are **no edges between $A_i$ and $A_j$ when $j \ge i + 2$** (`annulus_no_skip`).

This splits the colouring problem into three parts.

* **Vertices outside every shell are bipartite.** Suppose an odd closed walk of length $\ell$ stays outside every shell. Since $L_{\ell+1} \ge \ell$, it meets $T_{\ell+1} \subseteq C_{\ell+1}$, a contradiction. So the subgraph induced on this set has no odd closed walks and is 2-colourable.
* **$C_1 = T_1$ is finite**, so it can be coloured with $|T_1|$ colours.
* **The annuli $A_j$, $j \ge 2$,** are each 116-colourable (`annulus_colorable_116`, Step 3). Because only consecutive annuli can be adjacent, the even-indexed annuli can share one palette and the odd-indexed ones a second (`col_iUnion_parity`). So all of them together use $2 \cdot 116 = 232$ colours.

Adding up gives the bound $|T_1| + 232 + 2$.

### Step 3: colouring one annulus

Fix $j \ge 2$. The annulus $A_j$ is split into four pieces, using $38 + 38 + 38 + 2 = 116$ colours.

**The ball-carving lemma.** The workhorse is an elementary carving argument. Let $H$ be a finite graph with no odd closed walk of length $\le 2r + 1$, and suppose $|H| < (1 + \alpha)^r$. Then deleting at most $\alpha |H|$ vertices leaves a bipartite graph (`ball_carving_step`). Some ball of radius less than $r$ around a vertex grows by a factor less than $1 + \alpha$ at its next layer. Breadth-first-search parity properly 2-colours that ball, since an odd cycle inside it would be short. Its boundary layer is deleted, and the process repeats on the rest. The iteration sits inside `colorable_38_of_poly_bound`: there $\alpha = 1/N$, the graph has at most $N^{18}$ vertices, and the step is applied $19$ times, after which fewer than one vertex remains ($\alpha^{19} N^{18} < 1$). The $19$ rounds use $2 \cdot 19 = 38$ colours. So any graph whose size is polynomial in $N$ and whose odd closed walks are all much longer than its size suggests is 38-colourable.

**The four pieces of $A_j$.**

1. **Transversal vertices** $A_j \cap T_j$. They number at most $L_j^2$, and every odd closed walk contained in the induced graph on $A_j \cap T_j$ is long relative to $j$, because the earlier transversals already hit the short ones. So they are 38-colourable by ball carving (`piece0_colorable_38`).
2. **Stepping paths.** Every other vertex $v \in A_j \setminus T_j$ (`annulusPrime`) is joined to the earlier transversal set $S = T_1 \cup \dots \cup T_{j-1}$ (`shellS`) by a *stepping path* (`exists_stepping_path`). This path climbs one annulus per step and meets $S$ only at its start $u_0(v)$. If two adjacent vertices had stepping paths sharing an interior vertex, the two paths and the edge would close up into an odd closed walk that is short and avoids the relevant transversal, a contradiction. This is the *no-internal-intersection lemma* (`no_internal_intersection`).
3. **Exceptional vertices.** Two sets $X$ and $Y$ of polynomially bounded size, disjoint from $S$, collect the "bad" interior vertices (`exists_piece1_clean`, `exists_piece2_bip`). The vertices whose stepping paths pass through $X$, or through $Y$, are each coloured with 38 colours. This uses a quotient-graph argument, which contracts stepping paths to their exceptional vertices and applies ball carving to the quotient (`quotient_colorable_38`).
4. **Clean vertices.** In the remaining *clean* part, adjacent vertices never share a root $u_0$. An odd cycle there would lift, through the stepping paths and the roots, to many edge-disjoint odd closed walks in a set of controlled size. That contradicts the $t^2 \le |S|$ bound of Step 1. So the clean part is 2-colourable (`exists_piece2_bip`, with `qs_lift_one_cycle` and `qs_colorable_two`).

The huge constants ($2^{220}$, exponent $20$, the factors $256\,j^3 L^8$) are there to make every "much longer than" comparison in Steps 2–3 hold at once (`scaleL_sum_sq_le`, `scaleL_gt_two_j`).

### Conclusion

If $G$ had infinite chromatic number and satisfied the square-root bound, it would also be colourable with finitely many colours. The contradiction with `G.chromaticNumber = ⊤` is `OMA.disproof`.

## Remarks

* The argument works for arbitrary graphs, including infinite graphs of unbounded degree and uncountable ones. It uses no probabilistic tools, only walks, breadth-first layers, counting and Bernoulli's inequality. The file's header lists its four steps: "1. Short odd-walk transversals `T_L` of size `≤ L^2`, 2. A zero-skip-edge shell filtration `C_j = B_G(C_{j-1}, 1) ∪ T_j`, `A_j = C_j \ C_{j-1}`, 3. Stepping-path no-internal-intersection and quotient-graph odd-girth bounds, 4. Elementary ball-carving using Bernoulli's inequality."
* The only place the square root enters is Step 1. There, $t$ edge-disjoint odd walks in $S$ force $t \le \sqrt{|S|}$, which bounds the transversals polynomially in the scale. A deletion bound of the form $n^{1/2 + \delta}$ is not handled by this proof.
* On Left to Solve, a separate reduction `R1` of the same statement, aimed at the positive answer, splits it into finite steps. Its step `H1`, a finite-graph construction for chromatic number above $3$ with deletion bound $\varepsilon\sqrt{|S|}$, was proved by the same author. Finite graphs alone cannot contradict the theorem above, which concerns a single graph of infinite chromatic number.

## Credits

The accepted disproof is credited on Left to Solve to [@preternatural-tocsin, using Antigravity and Gemini 4 Neon](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/2245). The file now on `main`, which this text describes and whose lemma names it uses (`proofs/Erdos74.erdos_74.variants.sqrt.lean`, about 1,300 lines, kernel-checked with only the standard axioms), is the shorter proof by Cameron Lyons from commit acd3f14 ("Erdos74.erdos_74.variants.sqrt (shorter proof)"). The site classifies it as an open problem solved. The question is Erdős's, as recorded in Erdős Problem 74 on erdosproblems.com. The quantity $\beta_G(n)$ and the almost-bipartite framework are from Erdős, Hajnal and Szemerédi (1982). The formal statement is from Google DeepMind's Formal Conjectures.

This is an AI-drafted exposition of the shorter Lean proof now on `main`. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The overview follows the statements of the cited Lean lemmas and the proof's own header. The description of the inner annulus argument (Step 3, pieces 2–4) is a summary of the lemma statements rather than a line-by-line reading. Corrections and a human-checked version are welcome. The erdosproblems.com page could not be fetched while drafting, so the history above is limited to what the Formal Conjectures file records.
