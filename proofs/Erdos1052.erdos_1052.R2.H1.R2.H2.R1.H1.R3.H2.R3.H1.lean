import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R3.H2.R3
-- Credit: @theopavlove
-- A prime p != 2 dividing 1 + q ^ r makes q a unit of ZMod p whose multiplicative order
-- divides both p - 1 (it lies in the unit group) and 2 * r (since q ^ r = -1), but not r.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R3.H1 := by
  intro p q r hp h2 hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  have h2p : 2 < p := by have := hp.two_le; omega
  haveI : Fact (2 < p) := ⟨h2p⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hp2 : p ∣ 2 := by simpa using hdiv
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    have hpge : 2 ≤ p := hp.two_le
    exact h2 (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hdiv' : p ∣ 1 + q ^ r := ⟨k, hk⟩
  have hzero : ((1 + q ^ r : ℕ) : ZMod p) = 0 := by
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hsum : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by simpa using hzero
  have hneg : (q : ZMod p) ^ r = -1 := by
    rw [add_comm] at hsum
    exact add_eq_zero_iff_eq_neg.mp hsum
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hq
    have h01 : (0 : ZMod p) = -1 := by rw [← hneg, hq, zero_pow hr0]
    have hone0 : (1 : ZMod p) = 0 := by
      have hc := congrArg (fun t : ZMod p => t + 1) h01
      simpa using hc
    exact one_ne_zero hone0
  have hsq : ((q : ZMod p) ^ r) * ((q : ZMod p) ^ r) = 1 := by
    rw [hneg]
    ring
  have h2r : (q : ZMod p) ^ (2 * r) = 1 := by
    rw [Nat.mul_comm 2 r, pow_mul, pow_two]
    exact hsq
  refine ⟨?_, ?_, orderOf_dvd_iff_pow_eq_one.mpr h2r, ?_⟩
  · rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpq
    have hqr : p ∣ q ^ r := dvd_trans hpq (dvd_pow_self q hr0)
    have hone : p ∣ 1 := by
      have hsub : p ∣ 1 + q ^ r - q ^ r := Nat.dvd_sub hdiv' hqr
      simpa using hsub
    exact hp.not_dvd_one hone
  · exact ZMod.orderOf_dvd_card_sub_one hq0
  · intro hd
    have hone : (q : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hcon : (-1 : ZMod p) = 1 := by rw [← hneg]; exact hone
    exact ZMod.neg_one_ne_one hcon
