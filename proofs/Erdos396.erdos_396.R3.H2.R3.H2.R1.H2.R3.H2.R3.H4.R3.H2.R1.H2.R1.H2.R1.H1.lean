import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Kummer counting identifies the valuation with the carries in n + n. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  have hfac : (Nat.centralBinom n).factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter
        fun j => p ^ j ≤ n % p ^ j + n % p ^ j).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  rw [hfac]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_Icc, two_mul] at hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj.1.1, by omega⟩, hj.2⟩
