import Mathlib

/-!
# Minimum of the product of linear forms over a lattice

Source: MathOverflow question 149232, https://mathoverflow.net/questions/149232

For `n` real linear forms `y_j = ∑_k a_{jk} x_k` with non-singular coefficient matrix of
determinant `D`, Siegel (Lectures on the Geometry of Numbers, IX.1) shows
`min_{x ∈ ℤⁿ ∖ 0} |y_1 ⋯ y_n| ≤ n! |D| / nⁿ`. The question lets `c_n` be the best possible
constant in `min |y_1 ⋯ y_n| ≤ c_n |D|`, recalls `c_2 = 1/√5` (Hurwitz, Korkine–Zolotarev) and
`c_3 = 1/7` (Davenport), and asks what is known about `c_n` beyond that.

In both known cases the extremal forms come from the totally real field of least discriminant
(`5` for `n = 2`, `49` for `n = 3`), and the value of `c_4` is still not known (see e.g.
arXiv:2411.12264, whose introduction notes that even for `n = 4` the precise value is unknown). The
totally real quartic field of least discriminant has discriminant `725`; its ring of integers,
embedded by the four real embeddings, gives forms with `min |y_1 ⋯ y_4| = |D| / √725`, so
`c_4 ≥ 1/√725`. `main` states that this is the best possible constant, `c_4 = 1/√725`, as the
conjunction of the open upper bound and the attained lower bound.

Formalization. A coefficient matrix `A : Matrix (Fin 4) (Fin 4) ℝ` with `A.det ≠ 0` gives the
forms `y = A x`. `productMin A` is the infimum of `|y_1 y_2 y_3 y_4|` over nonzero integer
vectors `x`. The infimum is used instead of a minimum so that nothing depends on whether it is
attained.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_149232

noncomputable def productMin (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ⨅ x : {x : Fin 4 → ℤ // x ≠ 0}, |∏ i, A.mulVec (fun j => (x.1 j : ℝ)) i|

theorem main :
    (∀ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 → productMin A ≤ |A.det| / Real.sqrt 725) ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ |A.det| / Real.sqrt 725 ≤ productMin A := by
  sorry

end OMA.S_mo_149232
