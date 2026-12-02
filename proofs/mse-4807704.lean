import OMAStatements.S_mse_4807704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4807704.main := by
  intro X Y f A B
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨hA, x, hx, e⟩
    exact ⟨hA, by rw [← e]; exact hx⟩
  · rintro ⟨⟨a, ha, rfl⟩, hB⟩
    exact ⟨⟨a, ha, rfl⟩, a, hB, rfl⟩
