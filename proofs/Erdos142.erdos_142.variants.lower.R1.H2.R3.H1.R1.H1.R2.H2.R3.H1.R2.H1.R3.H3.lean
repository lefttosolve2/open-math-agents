import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H3 := by
  intro A a d N' hd
  let f : ℕ → ℕ := fun i => a + i * d
  have hinj : Function.Injective f := by
    intro i j hij
    have hmul : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have himage : ((Finset.range N').filter (fun i => a + i * d ∈ A)).image f =
      ((Finset.range N').image f) ∩ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiA : a + i * d ∈ A := (Finset.mem_filter.mp hi).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩, hiA⟩
    · intro hx
      obtain ⟨hxim, hxA⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxim
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hxA⟩, rfl⟩
  calc
    ((Finset.range N').filter (fun i => a + i * d ∈ A)).card
        = (((Finset.range N').filter (fun i => a + i * d ∈ A)).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ = (((Finset.range N').image (fun i => a + i * d)) ∩ A).card := by
          rw [himage]
