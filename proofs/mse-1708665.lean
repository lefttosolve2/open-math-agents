import OMAStatements.S_mse_1708665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1708665.main := by
  intro V _ _ _ G _ r hG hGc
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h1 := hG.degree_eq v
  have h2 := hGc.degree_eq v
  rw [SimpleGraph.degree_compl, h1] at h2
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨r, by omega⟩
