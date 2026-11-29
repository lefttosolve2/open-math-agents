import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R41.H1.R3.H1
-- Credit: @Kaarssteun

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3.H1 := by
  intro N A hA
  have h1 := Finset.le_card_add_mul_addEnergy A A
  have h2 : (A + A).card ≤ 2 * N := by
    have hsub : A + A ⊆ Finset.Icc 2 (2 * N) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp (hA hb)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
    _ ≤ (A + A).card * Finset.addEnergy A A := h1
    _ ≤ 2 * N * Finset.addEnergy A A := Nat.mul_le_mul_right _ h2
