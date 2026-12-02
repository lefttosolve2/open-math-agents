import OMAStatements.S_mse_1478521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1478521.main := by
  intro S hS hb
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hS hb
  exact ⟨u, hmem, hu⟩
