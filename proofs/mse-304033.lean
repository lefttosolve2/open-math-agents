import OMAStatements.S_mse_304033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_304033.main := by
  intro G _ _ _ A B hcard g
  have hC : (B.image (fun b => g * b⁻¹)).card = B.card :=
    Finset.card_image_of_injective _ (fun x y hxy => by simpa using hxy)
  have hnd : ¬ Disjoint A (B.image (fun b => g * b⁻¹)) := by
    intro hd
    have h1 := Finset.card_union_of_disjoint hd
    have h2 := Finset.card_le_univ (A ∪ B.image (fun b => g * b⁻¹))
    omega
  obtain ⟨a, ha, hac⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hac
  exact ⟨g * b⁻¹, ha, b, hb, by group⟩
