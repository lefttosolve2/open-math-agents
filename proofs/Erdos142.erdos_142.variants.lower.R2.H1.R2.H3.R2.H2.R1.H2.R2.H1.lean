import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H2.R2.H1:
-- hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H2.R2.
-- Credit: @sungatetop
-- H1 := ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
