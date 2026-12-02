import OMAStatements.S_mse_11573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_11573.main := by
  intro X Y Z f g hg hs b
  obtain ⟨a, ha⟩ := hs (g b)
  exact ⟨a, hg ha⟩
