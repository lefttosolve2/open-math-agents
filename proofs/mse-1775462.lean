import OMAStatements.S_mse_1775462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1775462.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨9 * m + 1, ?_⟩
    have e : (3 : ℤ) ^ (2 * (k + 1)) = 3 ^ (2 * k) * 9 := by ring
    rw [e]
    linarith
