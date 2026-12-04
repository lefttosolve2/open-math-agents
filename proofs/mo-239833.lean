import OMAStatements.S_mo_239833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have e : ((a : ℝ) / (q : ℝ)) * (x + q) + b = ((a : ℝ) / (q : ℝ)) * x + b + (a : ℝ) := by
    have e1 : (a : ℝ) / (q : ℝ) * (q : ℝ) = (a : ℝ) := div_mul_cancel₀ _ hq'
    rw [mul_add, e1]
    ring
  rw [e, Int.fract_add_intCast]
