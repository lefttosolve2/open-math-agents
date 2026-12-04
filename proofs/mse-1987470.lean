import OMAStatements.S_mse_1987470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1987470.main := by
  intro R _ a b ha hb hab
  by_cases hba : b * a = 0
  · exact ⟨a, ha, ⟨b, hb, hab⟩, ⟨b, hb, hba⟩⟩
  · refine ⟨b * a, hba, ⟨b, hb, ?_⟩, ⟨a, ha, ?_⟩⟩
    · rw [mul_assoc, hab, mul_zero]
    · rw [← mul_assoc, hab, zero_mul]
