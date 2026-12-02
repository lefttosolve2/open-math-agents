import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H4_R1
import Mathlib
-- Adapted for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H4.R1.H1 from the merged proof proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R1.H1.lean (same hypothesis, Apache-2.0); credits below are kept.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H4_R1.H1 := by
  intro n hn
  have hfac : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  refine ⟨?_, hfac⟩
  rw [hfac]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp hn)).mpr le_rfl
