import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H3 := by
  intro A a d N' hd
  have hf : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i1 i2 h
    have h1 : i1 * d = i2 * d := Nat.add_left_cancel h
    exact Nat.mul_right_cancel hd h1
  have himg :
      ((Finset.range N').filter (fun i => a + i * d ∈ A)).image (fun i => a + i * d) =
        ((Finset.range N').image (fun i => a + i * d)) ∩ A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hi, hmem⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hmem⟩
    · rintro ⟨⟨i, hi, rfl⟩, hmem⟩
      exact ⟨i, ⟨hi, hmem⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hf]
