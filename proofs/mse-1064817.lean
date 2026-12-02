import OMAStatements.S_mse_1064817
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1064817.main := by
  intro G _ _ n h x
  exact ⟨(powCoprime h).symm x, by simpa using (powCoprime h).apply_symm_apply x⟩
