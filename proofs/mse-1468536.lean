import OMAStatements.S_mse_1468536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1468536.main := by
  intro a b L ha hab
  have h := ha.sub hab
  simp only [sub_sub_cancel, sub_zero] at h
  exact h
