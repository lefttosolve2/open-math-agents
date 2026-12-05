import OMAStatements.S_mo_217754
import Mathlib

/-!
Sauer-Shelah: a family has at most as many sets as it shatters (`Finset.card_le_card_shatterer`),
and the number of shattered sets is bounded by the binomial sum (`Finset.card_shatterer_le_sum_vcDim`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have h := (Finset.card_le_card_shatterer F).trans (Finset.card_shatterer_le_sum_vcDim (𝒜 := F))
  rwa [Fintype.card_fin] at h
