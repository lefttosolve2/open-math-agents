import OMAStatements.S_mo_377374
import Mathlib

/-! As `F 1 0 = 0`, the lower left entry of `A * F` is `A 1 0 * F 0 0`, and `F 0 0 ≠ 0` because
`det F = F 0 0 * F 1 1 ≠ 0`. A matrix `V` with `V + A * F = 0` is `-(A * F)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_377374.main := by
  intro K _ A F hdet hF
  have hAF : (A * F) 1 0 = A 1 0 * F 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hF, mul_zero, add_zero]
  have hF00 : F 0 0 ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_fin_two, h0, hF, zero_mul, mul_zero, sub_zero]
  constructor
  · rintro ⟨V, hV, hVA⟩
    have h1 := congrFun (congrFun hVA 1) 0
    rw [Matrix.add_apply, hV, zero_add, hAF, Matrix.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right hF00
  · intro hA
    exact ⟨-(A * F), by rw [Matrix.neg_apply, hAF, hA, zero_mul, neg_zero], neg_add_cancel _⟩
