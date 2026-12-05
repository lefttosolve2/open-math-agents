import OMAStatements.S_mse_2430397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2430397.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + ((k : ℤ) + 1) * 4 ^ k, by push_cast; linear_combination hc⟩
