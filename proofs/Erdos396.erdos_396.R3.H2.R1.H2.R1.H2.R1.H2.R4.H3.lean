import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H3` -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H3 := by
  intro p n hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hlt' : (Nat.digits p (n + n)).sum < (Nat.digits p n).sum + (Nat.digits p n).sum := by
    simpa [two_mul] using hlt
  have hpos_mul : 0 < (p - 1) * padicValNat p ((n + n).choose n) := by omega
  have hpos_val : 1 ≤ padicValNat p ((n + n).choose n) := by
    by_contra h0
    have hz : padicValNat p ((n + n).choose n) = 0 := by omega
    rw [hz, mul_zero] at hpos_mul; omega
  have hfac_pos : 1 ≤ ((n + n).choose n).factorization p := by
    rw [Nat.factorization_def _ hp]; exact hpos_val
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))] at hfac_pos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hfac_pos)
  rw [mem_filter, mem_Ico] at hj
  have hj_le2n : j < 2 * n + 1 := by
    have hlog_le : Nat.log p (n + n) ≤ n + n := Nat.log_le_self p (n + n)
    omega
  have hj_mem : j ∈ Ico 1 (2 * n + 1) := mem_Ico.mpr ⟨hj.1.1, hj_le2n⟩
  exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨hj_mem, by omega⟩⟩
