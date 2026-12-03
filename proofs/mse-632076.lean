import OMAStatements.S_mse_632076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_632076.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨7 * m + n, ?_⟩
    rw [pow_succ]
    push_cast
    linarith
