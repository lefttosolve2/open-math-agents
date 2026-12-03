import OMAStatements.S_mse_4542322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4542322.main := by
  intro n a h
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 h
  exact ⟨i, hi⟩
