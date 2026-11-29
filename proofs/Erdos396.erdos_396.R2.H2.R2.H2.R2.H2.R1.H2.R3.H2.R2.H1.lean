import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n i hp hip hin hdvd h2i
  haveI := Fact.mk hp
  have hmod : n % p = i := by
    have hn : n = (n - i) + i := by omega
    rw [hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hip]
  have hpos : 0 < (Nat.centralBinom n).factorization p := by
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
      padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, pow_one]
    refine ⟨⟨le_rfl, Nat.succ_lt_succ (Nat.pos_of_ne_zero ?_)⟩, ?_⟩
    · intro h0
      have := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
      rw [h0] at this; norm_num at this
      omega
    · rw [show 2 * n - n = n by omega, hmod]; omega
  exact Nat.dvd_of_factorization_pos hpos.ne'
