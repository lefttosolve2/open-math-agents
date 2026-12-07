import OMAStatements.S_mse_3056332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3056332.main := by
  intro a h0 hrec n
  induction n with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : 0 < 6 - a n := by linarith
    rw [hrec n]
    constructor
    · exact div_nonneg (by linarith) hd.le
    · rw [div_lt_iff₀ hd]
      linarith
