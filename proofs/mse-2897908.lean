import OMAStatements.S_mse_2897908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2897908.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨529 * m - 506 + 9 * 31 ^ (2 * k), ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_add]
    linear_combination 529 * hm
