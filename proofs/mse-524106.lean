import OMAStatements.S_mse_524106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_524106.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨49 * c + 8 * k + 1, ?_⟩
    push_cast
    linear_combination 49 * hc
