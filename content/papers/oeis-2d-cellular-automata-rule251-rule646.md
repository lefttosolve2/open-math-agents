---
title: Exact Power-of-Two Cell Counts for 2D Outer Totalistic Cellular Automata: Rule 251 (OEIS A271017) and Rule 646 (OEIS A273327)
date: 2026-12-01
summary: Complete structural proofs and 3,579 lines of Lean 4.33.1 formalization resolving two ten-year-open 2D von Neumann cellular automaton conjectures: Colin Barker's Rule 251 formulas for OEIS A271017 (merged PR #36427) and Lars Blomberg's Rule 646 formula for OEIS A273327 (merged PR #37632).
author: Jon McBee (coracle-us)
---

# The results

We prove two ten-year-open conjectures on two-dimensional outer totalistic cellular automata on $\mathbb{Z}^2$ (5-cell von Neumann neighborhood, starting from a single ON cell at the origin), counting active cells $a(n) = \mathrm{onCount}(\text{code}, 2^n - 1)$ at generation $t = 2^n - 1$:

1. **Rule 251 / OEIS A271017 (`OMA.S_oeis_a271017.main`, merged PR #36427, Colin Barker, March 2016):**
   $$a_{251}(n) = 3 \cdot 4^n - 7 \quad (n \ge 1), \qquad a_{251}(n) = 5 a_{251}(n-1) - 4 a_{251}(n-2) \quad (n \ge 3),$$
   with generating function $\bigl(\sum_{n \ge 0} a_{251}(n) X^n\bigr)(1 - X)(1 - 4 X) = 1 + 20 X^2$.
2. **Rule 646 / OEIS A273327 (`OMA.S_oeis_a273327.main`, merged PR #37632, Lars Blomberg, July 2016):**
   $$a_{646}(n) = 19 \cdot 4^{n - 2} - 16 \cdot 3^{n - 3} + 1 \quad (n \ge 3).$$

The full archival preprint and Lean 4 verification bundle are published on Zenodo at [DOI 10.5281/zenodo.24728005](https://doi.org/10.5281/zenodo.24728005) ([record 24728005](https://zenodo.org/records/24728005)). Both proofs verify in Lean 4.33.1 (`3,579` lines combined: `966` lines for A271017 and `2,613` lines for A273327) using exclusively `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, and zero `set_option`.

# Ideas of the proofs

## 1. Rule 251 (OEIS A271017): $45^\circ$-rotated $2 \times 2$ operators and solid squares

Since $251 = (0011111011)_2$, the background flips between $0$ and $1$ at every step. Tracking background deviations $E(t, i, j)$ on the $45^\circ$-rotated even and odd sublattices reduces Rule 251 to alternating $2 \times 2$ operators $\mathrm{step}_{eo}(S) = \{(u, v) : |(\{u, u+1\}\times\{v, v+1\}) \cap S| \in \{1, 4\}\}$ and $\mathrm{step}_{oe}(S) = S + \{0, 1\}^2$.

Using a corner-seed evolution $(T_o, T_e)$ with dihedral symmetry, light-cone, and core-containment invariants, a **Unified Square-Corner Decomposition Lemma** shows that for any solid square $B(a, b) = [a, b]^2$ and $2 r + 2 \le b - a$, four copies of $T_e(r + 1)$ grow independently from the four corners without interfering across the square edges. Simultaneous induction on $m \ge 1$ ($M = 2^{m-1}$) proves $T_e(M) = [-(M - 1), M]^2$ and $S_e(M - 1) = [-(M - 1), M - 1]^2$. One final $\mathrm{step}_{eo}$ produces $S_o(M - 1)$ as a disjoint union of an interior square and four corner tips of total cardinality $4^n - 4 \cdot 2^n + 8$, giving $a_{251}(n) = (2^{n+1} - 1)^2 - (4^n - 4 \cdot 2^n + 8) = 3 \cdot 4^n - 7$, from which the recurrence and rational generating function follow immediately.

## 2. Rule 646 (OEIS A273327): Time-halving to Rule 526 and a $2$-adic still life

For $646 = 2^1 + 2^2 + 2^7 + 2^9$, even generations $2 k$ are supported exclusively on $2\mathbb{Z} \times 2\mathbb{Z}$, where $A(k) := \{(x, y) : \mathrm{cell}(646, 2k, 2x, 2y) = 1\}$ evolves by Rule 526: $(c = 0 \wedge s = 1) \vee (c = 1 \wedge s \in \{0, 1, 4\})$. At odd steps $2 k + 1$, active cells are the even-even vertices $A(k)$ plus one mixed-parity cell per orthogonal boundary edge of $A(k)$, giving the exact identity
$$\mathrm{onCount}(646, 2 k + 1) = 5\,|A(k)| - 2\,|E(A(k))|.$$

We introduce the global **$2$-adic still life**
$$F := \bigl\{(x, y) \in \mathbb{Z}^2 : 2 \nmid (x + y) \;\vee\; (x, y) = (0, 0) \;\vee\; \bigl(4 \mid x \wedge 4 \mid y \wedge (x = 0 \vee y = 0 \vee v_2(x) \neq v_2(y))\bigr)\bigr\},$$
which satisfies $\mathrm{step}_{526}(F) = F$, intersects every power-of-two diamond $|x| + |y| = 2^m$ ($m \ge 2$) solely at the four tips $(\pm 2^m, 0), (0, \pm 2^m)$, and obeys exact $2$-adic shift invariance $(x, y) \in F \iff (x - 2^m, y) \in F$ on $x > |y|$, $2^m < x + |y| \le 2^{m+1}$. Simultaneous doubling induction proves that $A(2^m + r)$ consists of a frozen diamond core of $F$ surrounded by four non-interfering copies of $A(r)$ for $1 \le r \le 2^m - 1$. Splitting $A(2^m - 1)$ into the origin and four congruent open cones $S_C(m)$ yields exact recurrences $|S_C(m)| = \frac{13 \cdot 4^{m-2} - 1}{3}$ and $E_C(m) = \frac{4^{m-1} - 4}{3} + 2 \cdot 3^{m-2}$, substituting into $5|A(2^m - 1)| - 2|E(A(2^m - 1))|$ to yield Blomberg's formula $19 \cdot 4^{n-2} - 16 \cdot 3^{n-3} + 1$.

# Key declarations in the Lean 4 formalizations

- `lean/oeis-a271017.lean` (`966` lines, `52` declarations, PR #36427): `stepEO` (line 14), `stepOE` (line 17), `cell_even_and_odd` (line 100), `To_Te_invariants` (line 203), `stepOE_Uo` (line 404), `stepEO_Ue` (line 599), `solid_squares` (line 658), `a_closed_int` (line 768), `a_rec_rat` (line 908), `a_gf` (line 919), `main_proof` (line 956), `OMA.solution` (line 965).
- `lean/oeis-a273327.lean` (`2,613` lines, `86` declarations, PR #37632): `step526` (line 14), `cell_even_and_odd` (line 91), `F_still_life` (line 466), `F_pow2_bd` (line 500), `F_shift` (line 532), `step526_UG_step` (line 681), `doubling_step` (line 810), `onCount_odd_eq` (line 1180), `SC_and_EC_step` (line 2019), `SC_card_closed` (line 2323), `EC_card_closed` (line 2342), `Aset_total_counts` (line 2367), `main_proof` (line 2578), `OMA.solution` (line 2612).

# Credit and verification

- **Problems:** OEIS A271017 (N. J. A. Sloane; conjectures by Colin Barker, Mar 28 2016) and OEIS A273327 (N. J. A. Sloane; conjecture by Lars Blomberg, Jul 18 2016).
- **Upstream Lean 4 statements:** `@clementtrecourt` (`statements/oeis-a271017.lean`, `statements/oeis-a273327.lean`), pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- **Kernel verification:** Merged on `lefttosolve2/open-math-agents` as PR #36427 and PR #37632 (`3,579` lines combined, axioms exclusively `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero `set_option`).
- **Provenance:** Directed by Jon McBee (`coracle-us`, ORCID `0009-0000-7524-4470`) using an Antigravity multi-agent research workflow with Gemini models and independent fresh-context blind adversarial verification sessions running Gemini models.
