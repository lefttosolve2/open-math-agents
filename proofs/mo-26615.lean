import OMAStatements.S_mo_26615
import Mathlib

namespace OMA.B26615

theorem key (x y : ℝ) (hy : y ^ 2 < 1 / 5000) :
    0 ≤ x ^ 2 * y ^ 2 + y ^ 10 - 10000 * x * y ^ 8 := by
  have h6 : 0 ≤ y ^ 6 := by positivity
  have h8 : 0 ≤ y ^ 8 := by positivity
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 0 ≤ x * y ^ 6 * (2 - 10000 * y ^ 2) :=
      mul_nonneg (mul_nonneg hx h6) (by linarith)
    nlinarith [sq_nonneg (x * y - y ^ 5)]
  · have h1 : 0 ≤ -x * y ^ 8 := mul_nonneg (by linarith) h8
    nlinarith [sq_nonneg (x * y), sq_nonneg (y ^ 5)]

end OMA.B26615

theorem OMA.solution : type_of% @OMA.S_mo_26615.main := by
  refine ⟨1 / 5000, by norm_num, ?_⟩
  intro x y hpos hlt
  simp only [OMA.S_mo_26615.f]
  have hy : y ^ 2 < 1 / 5000 := by nlinarith [sq_nonneg x]
  have hk := OMA.B26615.key x y hy
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    have hy0 : y ≠ 0 := by
      rintro rfl
      norm_num at hpos
    have : 0 < y ^ 10 := by positivity
    norm_num
    linarith
  · have : 0 < x ^ 10 := by positivity
    norm_num
    linarith
