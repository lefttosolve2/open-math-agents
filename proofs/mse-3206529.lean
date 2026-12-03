import OMAStatements.S_mse_3206529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3206529.main := by
  intro K _ X
  exact ⟨X →₀ K, inferInstance, inferInstance, ⟨Finsupp.basisSingleOne⟩⟩
