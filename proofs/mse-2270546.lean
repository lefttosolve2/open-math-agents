import OMAStatements.S_mse_2270546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2270546.main := by
  intro A B hA hB h
  obtain ⟨b, hb, hlt⟩ := exists_lt_of_lt_csSup hB h
  exact ⟨b, hb, fun a ha => (le_csSup hA ha).trans hlt.le⟩
