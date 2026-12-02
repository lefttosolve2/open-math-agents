import OMAStatements.S_mse_226855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_226855.main := by
  intro S hne hb
  exact ⟨sSup _, isLUB_csSup (hne.image _) hb⟩
