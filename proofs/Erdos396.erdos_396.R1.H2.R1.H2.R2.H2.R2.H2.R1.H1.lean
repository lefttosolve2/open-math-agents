import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p t hp
  haveI := Fact.mk hp
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp,
    padicValNat_choose (b := Nat.log p (2 * t) + 1) (by omega) (Nat.lt_succ_self _),
    show 2 * t - t = t by omega]
  apply Finset.card_le_card
  intro j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

