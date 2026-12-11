import OMAStatements.S_mse_4327913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4327913.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have e1 : 2 ^ (k + 1 + 2) * 5 ^ (2 * (k + 1) + 1) = 50 * (2 ^ (k + 2) * 5 ^ (2 * k + 1)) := by ring
    have e2 : 3 ^ (k + 1 + 2) * 2 ^ (2 * (k + 1) + 1) = 12 * (3 ^ (k + 2) * 2 ^ (2 * k + 1)) := by ring
    rw [e1, e2]
    refine ⟨12 * m + 2 * (2 ^ (k + 2) * 5 ^ (2 * k + 1)), ?_⟩
    first | linarith | omega | nlinarith [hm]
