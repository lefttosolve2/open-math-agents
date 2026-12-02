import OMAStatements.S_mse_792264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_792264.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have e1 : 11 ^ (n + 1 + 2) = 11 * 11 ^ (n + 2) := by ring
    have e2 : 12 ^ (2 * (n + 1) + 1) = 144 * 12 ^ (2 * n + 1) := by ring
    rw [e1, e2]
    exact ⟨11 * c + 12 ^ (2 * n + 1), by omega⟩
