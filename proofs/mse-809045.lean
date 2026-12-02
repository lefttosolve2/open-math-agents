import OMAStatements.S_mse_809045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_809045.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  exact ⟨GaloisField p 2, inferInstance, GaloisField.card p 2 (by norm_num)⟩
