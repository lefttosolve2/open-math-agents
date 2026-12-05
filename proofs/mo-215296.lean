import OMAStatements.S_mo_215296
import Mathlib

/-!
# Proof of MathOverflow 215296

Direct verification of `OMA.S_mo_215296.main`:
for `0 < r < 1`, the quadratic forms `x^2 ± 2*r*x*y + y^2` decompose as
`(1 - r) * (x^2 + y^2) + r * (x ± y)^2 > 0` for `(x, y) ≠ (0, 0)`,
`R r ≠ R (-r)` separates off-diagonal entries `r ≠ -r`, and `D r = D (-r)` by symmetry.
-/

namespace OMA.P_mo_215296

open OMA.S_mo_215296

private lemma sum_sq_pos {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  rcases hxy with hx | hy
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  · have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    linarith

private lemma main_proof : ∀ r : ℝ, 0 < r → r < 1 →
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + 2*r*x*y + y^2) ∧
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 - 2*r*x*y + y^2) ∧
    R r ≠ R (-r) ∧ D r = D (-r) := by
  intro r hr0 hr1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hsq : 0 < x ^ 2 + y ^ 2 := sum_sq_pos hxy
    have hid : x ^ 2 + 2 * r * x * y + y ^ 2 = (1 - r) * (x ^ 2 + y ^ 2) + r * (x + y) ^ 2 := by ring
    rw [hid]
    have h1 : 0 < (1 - r) * (x ^ 2 + y ^ 2) := mul_pos h1mr hsq
    have h2 : 0 ≤ r * (x + y) ^ 2 := mul_nonneg hr0.le (sq_nonneg _)
    linarith
  · intro x y hxy
    have hsq : 0 < x ^ 2 + y ^ 2 := sum_sq_pos hxy
    have hid : x ^ 2 - 2 * r * x * y + y ^ 2 = (1 - r) * (x ^ 2 + y ^ 2) + r * (x - y) ^ 2 := by ring
    rw [hid]
    have h1 : 0 < (1 - r) * (x ^ 2 + y ^ 2) := mul_pos h1mr hsq
    have h2 : 0 ≤ r * (x - y) ^ 2 := mul_nonneg hr0.le (sq_nonneg _)
    linarith
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    simp [R] at h01
    linarith
  · unfold D
    rw [show (1 : ℝ) + (-r) = 1 - r by ring, show (1 : ℝ) - (-r) = 1 + r by ring, add_comm]

end OMA.P_mo_215296

/-- Affirmative proof of `OMA.S_mo_215296.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_215296.main := OMA.P_mo_215296.main_proof
