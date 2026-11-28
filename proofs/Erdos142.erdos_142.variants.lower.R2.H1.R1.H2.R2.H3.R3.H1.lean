import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3

/-! The fourfold estimate in @ppleskov’s PR 37546 follows by twice applying the established interval doubling bound. -/

open OMA.R_Erdos142_erdos_142_variants_lower_R2 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H1 := by
  intro k _ N
  simpa only [← mul_assoc, show (2 : ℕ) * 2 = 4 by decide] using
    (maxCard_double_le k (2 * N)).trans (Nat.mul_le_mul_left 2 (maxCard_double_le k N))
