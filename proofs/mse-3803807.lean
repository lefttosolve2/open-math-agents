import OMAStatements.S_mse_3803807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3803807.main := by
  intro G _ H K _ _ _
  exact Subgroup.Normal.map ‹H.Normal› _ (QuotientGroup.mk'_surjective K)
