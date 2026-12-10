import OMAStatements.S_mo_140635
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_140635.main := by
  have e : (fun n : ℕ => (-1 : ℝ) ^ (2 * n) * Real.log (2 * n + 1)) = fun n : ℕ => Real.log (2 * (n : ℝ) + 1) := by
    funext n
    simp [pow_mul]
  rw [e]
  apply Real.tendsto_log_atTop.comp
  apply Filter.tendsto_atTop_add_const_right
  exact (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
