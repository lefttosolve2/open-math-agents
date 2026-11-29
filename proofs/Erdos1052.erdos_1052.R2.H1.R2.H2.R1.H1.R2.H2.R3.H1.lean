import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R3
-- Credit: @theopavlove
-- p ∣ 1 + q ^ r  exactly when the multiplicative order of q in ZMod p is nonzero,
-- divides 2 * r, and does not divide r: the order criterion for a prime divisor of x ^ r + 1.

open scoped Classical

lemma OMA.orderOf_dvd_two_mul_iff (p q r : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p ∣ 1 + q ^ r ↔
      orderOf (q : ZMod p) ≠ 0 ∧
      orderOf (q : ZMod p) ∣ 2 * r ∧
      ¬ orderOf (q : ZMod p) ∣ r) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2p : 2 < p := by have := hp.two_le; omega
  haveI : Fact (2 < p) := ⟨h2p⟩
  constructor
  · rintro ⟨k, hk⟩
    have hzero : ((1 + q ^ r : ℕ) : ZMod p) = 0 := by
      rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hsum : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
      simpa using hzero
    have hneg : (q : ZMod p) ^ r = -1 := by
      rw [add_comm] at hsum
      exact add_eq_zero_iff_eq_neg.mp hsum
    have hsq : ((q : ZMod p) ^ r) * ((q : ZMod p) ^ r) = 1 := by
      rw [hneg]
      ring
    have h2r : (q : ZMod p) ^ (2 * r) = 1 := by
      rw [Nat.mul_comm 2 r, pow_mul, pow_two]
      exact hsq
    have hr : r ≠ 0 := by
      rintro rfl
      have hp2 : p ∣ 2 := ⟨k, by simpa using hk⟩
      have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
      have hpge : 2 ≤ p := hp.two_le
      exact h2 (by omega)
    refine ⟨?_, orderOf_dvd_iff_pow_eq_one.mpr h2r, ?_⟩
    · rw [orderOf_ne_zero_iff]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * r, by omega, h2r⟩
    · intro hd
      have hone : (q : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      have hcon : (-1 : ZMod p) = 1 := by rw [← hneg]; exact hone
      exact ZMod.neg_one_ne_one hcon
  · rintro ⟨h0, hdvd, hndvd⟩
    have h2r : (q : ZMod p) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hsq : ((q : ZMod p) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm r 2]
      exact h2r
    have hfac : ((q : ZMod p) ^ r - 1) * ((q : ZMod p) ^ r + 1) = 0 := by
      calc ((q : ZMod p) ^ r - 1) * ((q : ZMod p) ^ r + 1)
          = ((q : ZMod p) ^ r) ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp h)) hndvd
    · have hneg : (q : ZMod p) ^ r = -1 := add_eq_zero_iff_eq_neg.mp h
      have hsum : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
        rw [hneg]
        ring
      have hmod : (1 + q ^ r) ≡ 0 [MOD p] := by
        have hcast : ((1 + q ^ r : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
          simpa using hsum
        exact (ZMod.natCast_eq_natCast_iff (1 + q ^ r) 0 p).mp hcast
      exact Nat.modEq_zero_iff_dvd.mp hmod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro p q r hp h2
  exact OMA.orderOf_dvd_two_mul_iff p q r hp h2
