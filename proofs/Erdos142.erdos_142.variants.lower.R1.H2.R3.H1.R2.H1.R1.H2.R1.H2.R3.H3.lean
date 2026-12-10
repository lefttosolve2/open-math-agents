import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H3 := by
  intro S a d M hd
  have hinj : Function.Injective (fun j : ℕ => a + j * d) := by
    intro x y h
    have h' : x * d = y * d := by
      simp only at h
      omega
    exact Nat.eq_of_mul_eq_mul_right hd h'
  have key : ((Finset.Icc 1 M).image (fun j => a + j * d)) ∩ S =
      ((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).image (fun j => a + j * d) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      exact ⟨j, ⟨hj, hx⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hx⟩
  rw [key, Finset.card_image_of_injective _ hinj]
