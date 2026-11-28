import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3

-- Problem: Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R3.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H1 := by
  intro k _ N
  have h1 : Erdos142.r k (2 * (2 * N)) ≤ 2 * Erdos142.r k (2 * N) := by
    simpa [Erdos142.r, two_mul] using
      OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le k (2 * N) (2 * N)
  have h2 : Erdos142.r k (2 * N) ≤ 2 * Erdos142.r k N := by
    simpa [Erdos142.r, two_mul] using
      OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le k N N
  have h4 : 4 * N = 2 * (2 * N) := by omega
  rw [h4]
  omega
