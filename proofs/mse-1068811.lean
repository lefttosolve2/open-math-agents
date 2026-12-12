import OMAStatements.S_mse_1068811
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1068811.main := by
  intro α A B h
  have hA : A ⊆ A \ B := by
    have h0 : A ∈ Set.powerset A := Set.mem_powerset (subset_refl A)
    rw [← h] at h0
    exact h0
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hb⟩
  exact (hA hx).2 hb
