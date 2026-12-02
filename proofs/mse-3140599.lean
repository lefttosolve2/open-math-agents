import OMAStatements.S_mse_3140599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3140599.main := by
  intro R _ _
  exact ⟨fun h x => IsLocalRing.isUnit_or_isUnit_one_sub_self x,
    fun h => IsLocalRing.of_isUnit_or_isUnit_one_sub_self h⟩
