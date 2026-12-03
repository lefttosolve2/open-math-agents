import OMAStatements.S_mse_261157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_261157.main := by
  intro A B f
  refine ⟨fun S => Set.subset_preimage_image f S, ?_⟩
  constructor
  · intro h a b hab
    have hb : b ∈ f ⁻¹' (f '' ({a} : Set A)) := ⟨a, rfl, hab⟩
    rw [← h {a}] at hb
    exact (Set.mem_singleton_iff.mp hb).symm
  · intro hf S
    exact (hf.preimage_image S).symm
