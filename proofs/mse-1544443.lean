import OMAStatements.S_mse_1544443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1544443.main := by
  intro a h0 hs n
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    rw [hs]
    have hp : 0 < 1 + a n := by linarith [ih.1]
    constructor
    · exact one_div_pos.mpr hp
    · rw [div_le_one hp]
      linarith [ih.1]
