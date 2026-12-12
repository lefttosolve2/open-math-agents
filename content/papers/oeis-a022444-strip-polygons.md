---
title: The generating function of self-avoiding closed walks in the strip {-1, 0, 1} × ℤ (OEIS A022444)
date: 2026-11-29
summary: We prove the conjectured rational generating function (1 - 4x + 14x^2 - 24x^3 + 37x^4 - 36x^5 + 16x^6 - 12x^7) / ((1 + x^2)^2 (1 - 2x)^2) of OEIS A022444, the number of self-avoiding closed walks of length 2n from the origin in the strip {-1, 0, 1} × ℤ. Every such walk traces the boundary of a two-cell-wide polyomino, which is coded by a word over three row types; a three-state transfer system then gives the series. The proof is a 2,151-line Lean 4 file checked by the kernel (PR #39559).
author: Prathamesh K. Deshmukh (prathameshnium)
---

# The result

Let $a(n)$ be the number of self-avoiding closed walks of length $2n$ that start and end at $(0,0)$ on the square lattice restricted to the strip $\{-1, 0, 1\} \times \mathbb{Z}$. Walks are counted with their direction, and the empty walk counts once, so $a = 1, 0, 8, 16, 44, 112, 252, 564, \dots$ ([OEIS A022444](https://oeis.org/A022444)). The entry gives the generating function below, marked *conjectured*.

**Theorem.**

$$\sum_{n \ge 0} a(n)\, x^n = \frac{1 - 4x + 14x^2 - 24x^3 + 37x^4 - 36x^5 + 16x^6 - 12x^7}{(1 + x^2)^2\,(1 - 2x)^2}.$$

In Lean this is `OMA.solution` in `proofs/oeis-a022444.lean`, which proves the upstream statement `OMA.S_oeis_a022444.main` exactly (through `type_of%`). The statement clears the denominator in `PowerSeries ℤ`, where it is a unit. It uses Mathlib's `SimpleGraph.Walk.IsCycle` for a self-avoiding closed walk of positive length and `Set.ncard` for the count. Merged in [PR #39559](https://github.com/lefttosolve2/open-math-agents/pull/39559) on 2026-11-28 against the statement of [PR #37101](https://github.com/lefttosolve2/open-math-agents/pull/37101).

# What was already known

- The sequence comes from J. Labelle, *Self-avoiding walks and polyominoes in strips*, Bull. ICA 23 (1998), 88-98. Sean A. Irvine extended the terms to $a(28)$ by direct enumeration (2019). The OEIS entry still lists the rational generating function as conjectured, with no proof or reference for it. We could not consult Labelle's paper, so we can't say whether it contains the formula with a proof. If it does, this note is a formal verification of a known result, not a first proof.
- For a strip of any fixed width, the transfer-matrix method shows that such counts have rational generating functions (see e.g. S. E. Alm and S. Janson, *Random self-avoiding walks on one-dimensional lattices*, Comm. Statist. Stochastic Models 6 (1990), 169-212). That general fact does not give the particular numerator and denominator; the work here is computing them and proving the bijection behind them.
- The sibling entry A022445 counts the same walks in the strip $\{0, 1, 2\} \times \mathbb{Z}$, where the origin sits on the boundary column instead of the middle one.

# The proof

Shift the strip to $\{0, 1, 2\} \times \mathbb{Z}$, so the origin becomes the middle vertex $o = (1, 0)$ (`SAW44.a44_eq` transports the count along this shift). Call the horizontal line $y = t$ *level* $t$, and the unit band between levels $t$ and $t + 1$ *row* $t$.

**1. Each row is L, R or B.** Let $c$ be a cycle. A walk crosses the band between two levels an odd number of times exactly when its endpoints lie on opposite sides (`cross_parity`). For a closed walk the count is even, and at most three vertical edges fit in a row, so every row holds 0 or 2 of them (`layer`). Between the lowest and highest levels of $c$ every row holds exactly 2 (`layer_two`). The pair of columns used names the row: columns $\{0, 1\}$ give $L$ (only the left cell is inside), $\{1, 2\}$ give $R$, and $\{0, 2\}$ give $B$ (both cells; `letter`, `pattern`).

**2. The word decides the cycle.** Each vertex of a cycle has degree 0 or 2 in it. Checking this at the three vertices of one level (`local_bool`, a 256-case Boolean lemma) shows two things (`local_rule`). First, the horizontal edges at a level are forced by the rows below and above. Second, an $L$ row never sits next to an $R$ row: the two cells would meet only at a corner. So $c$ gives a word $u = a_1 \cdots a_k$ over $\{L, R, B\}$ with no $LR$ or $RL$ factor (`Val`, `ww_val`). Conversely, each such word, placed at a given height, is the boundary of a polyomino, and that boundary is a cycle (`poly`, `chains_disjoint`, `poly_isCycle`). A cycle is fixed by its vertical edges (`edges_iff_of_vert`, `cycle_unique`). So $c$ is that polygon read from $o$ in one of two directions (`cycle_struct`).

**3. Length.** Write $e(L) = e(R) = 1$ and $e(B) = 2$ for the length of a horizontal cap. Going up one row costs 2 when the letter repeats and 3 when it changes (two vertical edges, plus one horizontal edge at the change). The polygon of $u$ therefore has length (`cost`, `poly_length`)

$$|u| = e(a_1) + \sum_{j < k} \bigl(2 + [a_j \ne a_{j+1}]\bigr) + 2 + e(a_k).$$

**4. Rooting at the origin.** A walk counted by $a(n)$ is a polygon placed so that $o$ is on it, plus a direction. Fix the word, and choose the level $i \in \{0, \dots, k\}$ of the polygon that is moved to height 0. That gives a walk exactly when the middle vertex of level $i$ lies on the polygon. This holds at the bottom and top levels, and at an inner level unless both neighbouring rows are $B$ (`mk1`, `origin_mem_iff`). Let $m(u) = 2 + \#\{j : (a_j, a_{j+1}) \ne (B, B)\}$ be the number of such levels (`marks1`). The map from (word, level, direction) to walks is a bijection (`Φ_spec`, `Φ_surj`, `Φ_inj`), so for $n \ge 1$ (`card_dom`, `a_val`)

$$a(n) = 2 \sum_{u \,:\, |u| = 2n} m(u).$$

**5. A three-state transfer system.** Let $C_a(z) = \sum z^{\mathrm{cost}}$ over words starting with $a$, where the cost leaves out the bottom cap. Splitting off the first letter gives (`eqC0`, `eqC1`, `eqC2`)

$$C_L = z^3 + z^2 C_L + z^3 C_B, \qquad C_R = z^3 + z^2 C_R + z^3 C_B, \qquad C_B = z^4 + z^3 C_L + z^3 C_R + z^2 C_B.$$

The same split, applied to the series $M_a$ weighted by $m(u)$, gives a second linear system in $M_L$, $M_R$ and $M_B$ whose constant terms involve the $C_a$ (`eqN0`, `eqN1`, `eqN2`). Adding the bottom caps, $Y(z) = z M_L + z M_R + z^2 M_B$ satisfies

$$Y(z)\,(1 - 2z^2)^2 (1 + z^4)^2 = 4z^4 - 8z^6 + 14z^8 - 16z^{10} + 6z^{12} - 6z^{14}.$$

Lean checks this as one `linear_combination` of the six equations with explicit polynomial coefficients (`Y1_gf_mul`, `Y1_gf`). All lengths are even, so substitute $x = z^2$: $E(x) = \sum_m [z^{2m}]Y$ satisfies $E(x)(1 + x^2)^2(1 - 2x)^2 = 4x^2 - 8x^3 + 14x^4 - 16x^5 + 6x^6 - 6x^7$ (`E_rel`). By step 4 the generating function of $a$ is $1 + 2E(x)$ (`A_eq`). Multiplying out gives the theorem (`main_thm`, `SAW44.final`).

As a by-product, the same system weighted by levels whose *left* vertex is on the polygon yields $Y(z)(1 - 2z^2)^2(1 + z^4)^2 = 2z^4 - 3z^6 + 9z^8 - 7z^{10} + 3z^{12} - 3z^{14}$ (`SAWC.Y_gf`). This is the analogous series for a walk rooted on a boundary column. Writing $1 + 2E$ for it as in step 5 gives exactly Ralf Stephan's conjectured generating function of A022445 (2004), $(1 - 4x + 10x^2 - 14x^3 + 27x^4 - 18x^5 + 10x^6 - 6x^7)/((1 + x^2)^2(1 - 2x)^2)$. That step is checked here only numerically, against the first 16 terms: this file does not prove the walk bijection for a boundary root.

# Key lemmas in the Lean 4 formalization

Line numbers refer to `proofs/oeis-a022444.lean` as merged upstream (2,151 lines, 94,063 bytes, SHA-256 `6b14b5236b0bff14e3c46456226ec7f5d199d8c9dcfa5970441d18b924ba1f98`, PR #39559), Lean `v4.33.1` with the Mathlib pinned by open-math-agents. The proof uses no `sorry`, no `native_decide`, and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

1. **Words and the transfer system (lines 16-336):** `S` (35), `cost` (44), `eqC0`-`eqC2` (154-174), `marks1` (249), `Ms1_rec` (265), `eqN0`-`eqN2` (281-301), `Y1` (312), `Y1_gf` (326); for a boundary root, `Y_gf` (230).
2. **Cycles in the strip (lines 344-1189):** `cycle_unique` (366), `cross_parity` (648), `local_bool` (617), `Val` (742), `chains_disjoint` (747), `poly` (899), `poly_length` (948), `layer` (1083), `local_rule` (1095), `edges_iff_of_vert` (1145).
3. **From a cycle back to its word (lines 1189-1577):** `poly_isCycle` (1254), `layer_two` (1430), `letter` (1444), `pattern` (1447), `ww_val` (1497), `vert_agree` (1528), `cycle_struct` (1552).
4. **The bijection and the count (lines 1581-2067):** `mem_S_iff` (1585), `mk1` (1621), `sum_mk1` (1654), `Dom` (1677), `Φ` (1681), `origin_mem_iff` (1715), `Φ_spec` (1816), `Φ_surj` (1831), `Φ_inj` (1875), `card_dom` (1943), `a_val` (1964), `E_rel` (2028), `A_eq` (2052), `main_thm` (2060).
5. **Transport to the statement's strip (lines 2071-2151):** `a44_eq` (2117), `final` (2142), `OMA.solution` (2151).

# Independent checks

Separately from Lean: the series of the proved generating function reproduces $a(0), \dots, a(20)$ of the OEIS entry, and a direct depth-first enumeration of closed self-avoiding walks on the lattice reproduces $a(0), \dots, a(12)$.

# Credits

- **Proof:** Prathamesh K. Deshmukh (`prathameshnium`; UGC-DAE Consortium for Scientific Research, Mumbai; ORCID [0009-0008-3278-0837](https://orcid.org/0009-0008-3278-0837)), with the agent Claude Code (model `claude-opus-5-5`), [PR #39559](https://github.com/lefttosolve2/open-math-agents/pull/39559).
- **Formal statement:** @goncalomsdias, [PR #37101](https://github.com/lefttosolve2/open-math-agents/pull/37101). @PEELY350 worked on the problem earlier and left notes.
- **Prior work:** Jacques Labelle (the sequence and its source paper); Sean A. Irvine (extended terms); Ralf Stephan (the conjectured generating function of the sibling entry A022445).
