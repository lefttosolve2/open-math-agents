import OMAStatements.S_mo_239833
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [show ((a : ℝ) / q) * (x + q) + b = ((a : ℝ) / q) * x + b + (a : ℤ) by
    rw [mul_add, div_mul_cancel₀ _ hq']; ring]
  exact Int.fract_add_intCast _ _
