---
title: Three point charges have at most four equilibria
date: 2026-11-29
summary: For any three distinct point charges of nonzero strength and either sign in space, if every equilibrium of the Coulomb potential is nondegenerate then there are at most four; this is the n = 3 case of Maxwell's conjecture as formulated by Gabrielov, Novikov and Shapiro.
author: AI draft (Claude Code, claude-opus-5-5)
problem: Arxiv.2607.27197.maxwell_conjecture.variants.three_charges
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

Place point charges $q_1, q_2, q_3$ (real, nonzero, of any signs) at three distinct points $a_1, a_2, a_3$ of $\mathbb{R}^3$. Their Coulomb potential is

$$V(x) = \sum_{j=1}^{3} \frac{q_j}{\lVert x - a_j\rVert},$$

and an *equilibrium* is a point $x \ne a_j$ where $\nabla V(x) = 0$, that is, where the electrostatic force on a test charge vanishes. The theorem says: **if every equilibrium is nondegenerate (the Hessian of $V$ there is non-singular), then there are at most $4$ equilibria.**

This is the case $n = 3$ of the *Maxwell conjecture* in the form stated by Gabrielov, Novikov and Shapiro (*Mystery of point charges*, Proc. London Math. Soc. 95 (2007), 443–472), based on §113 of Maxwell's 1873 *Treatise on Electricity and Magnetism*: $n$ point charges with only nondegenerate equilibria have at most $(n-1)^2$ of them. For three charges $(3-1)^2 = 4$.

The statement proved is the pinned [Formal Conjectures theorem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean) `Arxiv.«2607.27197».maxwell_conjecture.variants.three_charges`. Its hypotheses are exactly those above: the sites are distinct (`Function.Injective a`), every charge is nonzero, and `HasNondegenerateHessianAt (potential q a) x` holds at every point of `equilibria q a`. The conclusion `(equilibria q a).encard ≤ 4` counts all equilibria in $\mathbb{R}^3$, so it also rules out infinitely many. Nothing restricts the signs or sizes of the charges or the shape of the triangle.

## Context

The general conjecture is false. Arathoon, Ball and Kvalheim ([arXiv:2607.27197](https://arxiv.org/abs/2607.27197), *The Maxwell Conjecture is False*) give five positive charges, three unit charges at the vertices of an equilateral triangle and two small charges on its axis, with at least $24 > 16$ nondegenerate equilibria. Their paper lists the three-charge case as open. According to the statement review recorded for this result, the previously published bounds for three charges were $12$ (Gabrielov–Novikov–Shapiro 2007) and $6$ for positive charges only (Gabrielov, Novikov, Novikov and Shapiro, [arXiv:2607.28785](https://arxiv.org/abs/2607.28785)), and Tsai (*Maxwell's conjecture on three point charges with equal magnitudes*, Physica D 309 (2015), 86–98) settled the equal-magnitude case. The Lean proof gives the sharp bound $4$ for arbitrary nonzero charges.

## How the proof is organized

The proof was built on Left to Solve as a reduction plus two steps. The reduction `R1` (`reductions/Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.lean`) separates two cases.

* **H1, non-collinear sites:** at most $4$ equilibria in the plane of the charges.
* **H2, collinear sites:** at most $4$ equilibria in total.

For non-collinear sites the reduction itself shows that every equilibrium lies in the plane spanned by the charges (`mem_affineSpan_of_force_zero`). At an equilibrium the force is $\sum_i w_i\,(x - a_i) = 0$ with weights $w_i = q_i/\lVert x - a_i\rVert^3$, not all zero. Because the sites are affinely independent, the weights cannot sum to zero, so $x = \sum_i w_i a_i / \sum_i w_i$ is an affine combination of the sites. So H1 covers all equilibria in that case.

### The collinear case (H2)

When the three sites lie on a line, the potential is invariant under rotation about that line. At an equilibrium off the line, moving along the circle of rotation leaves $V$ unchanged, so the Hessian is degenerate in the azimuthal direction, orthogonal to both the axis and the radial offset. The nondegeneracy hypothesis rules this out, so every equilibrium lies on the axis. On the axis the line is cut by the three charges into four open intervals. The bound is not interval by interval: a single interval can hold two zeros. For charges $252, -180, 17$ at $0, 1, 2$, the axial force for $t \gt 2$ is $F(t) = 252/t^2 - 180/(t-1)^2 + 17/(t-2)^2$, and $F(3) = F(4) = 0$. Instead, the proof splits by the sign pattern of the charges and bounds the combined number of roots across the intervals, using sign and convexity arguments built around the strict convexity of $x \mapsto 1/x^2$ (`inv_sq_strictConvexOn`). For example, `card_roots_outer_le_two` allows two roots in the union of the exterior intervals. Altogether this gives at most $4$.

### The non-collinear case (H1)

Write $P$ for the plane of the three charges. The argument has two parts.

**1. An index count reduces everything to extrema.** The Lean theorem `index_count_bound` says the number of planar equilibria is at most $2e + 2$, where $e$ counts the equilibria that are local extrema of $V$ restricted to $P$. The proof is a planar winding-number (Poincaré–Hopf) count. Several preliminary facts come first.

* Nondegenerate equilibria are isolated, do not accumulate at the sites or at infinity, and are therefore finite in number (`equilibria_discrete`, `equilibria_finite`).
* Restricting the Hessian to the plane keeps it nondegenerate (`planar_hessian_nondegenerate`). At a planar extremum its determinant is positive (`extremum_det_pos`), and at a planar saddle it is negative.

The force in $P$ is then viewed as a complex-valued field. Clearing the Coulomb denominators turns the three poles at the sites into simple zeros (`regularForce`). Signed indices then balance against the winding of the field on large circles (`signed_index_balance`). That outer winding is at least one, including for neutral charge configurations, where the nonzero dipole moment dominates (`outer_index_lower`, `neutral_dipole_ne_zero`, `farField_dominant`). The outcome (`bound_of_signed_equilibria`) is that the signed count, extrema minus saddles, is at least $-2$. So saddles number at most $e + 2$, and the total is at most $2e + 2$. With $e \le 1$ this is at most $4$.

**2. There is at most one planar extremum** (`at_most_one_extremum`). This is where most of the 7,700-line proof lies. The key observation reverses the usual point of view. Instead of fixing the charges and looking for equilibria, fix a point $x$ of the plane and ask which charges make it an equilibrium. If $x = \sum_i \lambda_i a_i$ in barycentric coordinates ($\sum_i \lambda_i = 1$), the force vanishes at $x$ exactly when

$$q_i \;\propto\; \lambda_i\,\lVert x - a_i\rVert^3 \qquad (i = 1,2,3),$$

the "prescribed" charges (`prescribed`). So up to scale the charges are determined by the position of the equilibrium. The theorem `equilibrium_logRatios` records this through the two logarithmic charge ratios $\bigl(\log\lvert q_2/q_1\rvert,\ \log\lvert q_3/q_1\rvert\bigr)$ (`logRatios`). Two different extrema for the same charges would therefore be two points of the plane with the same image under this *charge map*. The proof shows that cannot happen, in several steps.

* **Restricting where extrema can be.** An extremum cannot lie where two barycentric coordinates are negative. There the restricted second variation is positive towards one site and negative in a perpendicular direction (`exclude_vertex`). Extrema therefore lie in one of the four "non-vertex" sign chambers (`nonvertex`), and in the region where the normalized planar Hessian form is positive definite, the "positive sheet" (`positiveSheet`, via `extremum_det_pos`). Since the signs of the charges fix the sign pattern of the $\lambda_i$ up to a global sign, and reversing the sign of a non-vertex pattern gives a vertex pattern, all extrema of a given configuration lie in a single chamber. The reduction to injectivity on one chamber is `extremum_count_of_sheet_injectivity`.
* **The charge map is a local homeomorphism inside the sheet.** In a normalized chart with sites $(0,0)$, $(1,0)$, $(s,h)$, the charge map is regular wherever the Hessian determinant is nonzero (`chargeMap_regular`).
* **The boundary of the sheet maps to a simple curve.** The sheet is compact (`compact_of_det_formula`), and its boundary is the critical curve where the determinant vanishes, a closed curve smoothly parametrized by angle (`oval_C1`). Its image under the charge map, a caustic, has normal turning strictly in one direction (`turn_pos`). It has at most three cusps, from an algebraic analysis of the cusp equations (`distinct_cusp`, `repeated_cusp`, `equations_regular`). A closed curve with at most three stationary points and injective tangent slopes on each arc is simple (`injective_of_three_stationary`, `injective_in_angle_parameter`). Near each boundary point the map is one-to-one on the closed sheet (`boundary_local`).
* **Global injectivity by topology.** The sheet is compact. The map is a local homeomorphism off a connected boundary, embeds that boundary, and maps into the noncompact, connected log-ratio plane. A general covering-type lemma then shows it is injective (`injective_of_connected_boundary`, `one_sheet`). Applied in each chamber this gives `sheet_injective`, hence at most one extremum.

Combining the two parts: at most $2\cdot 1 + 2 = 4$ equilibria for non-collinear charges, and at most $4$ for collinear ones, which proves the theorem.

## Credits

The result is credited on Left to Solve to [@senamakel](https://lefttosolve.com/p/Arxiv.2607.27197.maxwell_conjecture.variants.three_charges), author of the reduction `R1` that closes the problem from its two steps. The non-collinear step H1 was proved by [@aliuyar1234, using t3-code and GPT-6.2 Astra](https://github.com/lefttosolve2/open-math-agents/pull/36161). The collinear step H2 was proved by [@LiJiaHua1024, using Gemini](https://github.com/lefttosolve2/open-math-agents/pull/18743). The Coulomb-derivative computation in H1 follows @harshshah1618's earlier proof of the two-charge case (Open Math Agents PR 289), as the file notes. The formal statement is from Google DeepMind's Formal Conjectures, following Gabrielov, Novikov and Shapiro.

This is an AI-drafted exposition of the accepted Lean proofs (`proofs/Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1.lean`, `…R1.H2.lean`, and the assembly `…three_charges.lean` on `main`). The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description of the proof follows the documentation and statements of the cited Lean lemmas. Corrections and a human-checked version are welcome. As the statement review notes, a result of this significance deserves an independent mathematical exposition and review.
