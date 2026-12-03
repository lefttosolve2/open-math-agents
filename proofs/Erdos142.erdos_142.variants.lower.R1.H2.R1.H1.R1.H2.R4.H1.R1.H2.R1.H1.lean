import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H2_R1

-- Credit: @LordMike (port), @weed1231, source reduction PR #70431.
-- Known finite-average centering identity; the gain/patch core remains open.

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp_rw [sub_mul,Finset.expect_sub_distrib,← Finset.mul_expect]
  exact le_sub_iff_add_le
