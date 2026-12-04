import OMAStatements.S_mo_217754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have h := Finset.card_shatterer_le_sum_vcDim (𝒜 := F)
  rw [Fintype.card_fin] at h
  exact (Finset.card_le_card_shatterer F).trans h
