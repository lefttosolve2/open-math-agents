import OMAStatements.S_mse_1915864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1915864.main := by
  intro h
  apply Real.not_summable_one_div_natCast
  refine h (fun n => 1 / (n : ℝ)) ⟨1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_one_div_cancel (by exact_mod_cast hn.ne')]
    simp
