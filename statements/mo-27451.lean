import Mathlib

/-!
# A system of linear equations with linear constraints

Claim: given real coefficients `r_i` and subsets `P_1, ..., P_m` of `{1, ..., n}`, the
homogeneous linear system `∑_{p ∈ P_i} x_p - r_i ∑_{p ∈ P_i} y_p = 0` (for `i = 1..m`)
together with the bounds `0 ≤ x_p ≤ 1` and `0 ≤ y_p ≤ 1` (for `p = 1..n`) is considered;
the statement asserts that abundances `x`, `y` satisfying all of these exist.

Source: https://mathoverflow.net/questions/27451
-- Credit: @max-otc
-/

namespace OMA.S_mo_27451

open Classical in
/-- The equations and bounds in the source, for a choice of abundances. -/
def SatisfiesSystem (n m : ℕ) (P : Fin m → Set (Fin n)) (r : Fin m → ℝ)
    (x y : Fin n → ℝ) : Prop :=
  (∀ i, (∑ p ∈ Finset.univ.filter (· ∈ P i), x p)
      - r i * (∑ p ∈ Finset.univ.filter (· ∈ P i), y p) = 0) ∧
    (∀ p, 0 ≤ x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ y p ≤ 1)

theorem main :
    ∀ (n m : ℕ) (P : Fin m → Set (Fin n)) (r : Fin m → ℝ),
      ∃ x y : Fin n → ℝ, SatisfiesSystem n m P r x y := by
  sorry

end OMA.S_mo_27451
