import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro p q r hp hne
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := q
  have hsign : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by simpa using congrArg (fun x : ZMod p => x + 1) h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  constructor
  · intro hdiv
    have hr : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have h2 : p ∣ 2 := by simpa [hr0, pow_zero] using hdiv
      exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    have hnot : ¬ p ∣ q := by
      intro hdvd
      have hqr : p ∣ q ^ r := dvd_pow hdvd (Nat.ne_of_gt hr)
      exact hp.not_dvd_one ((Nat.dvd_add_left hqr).mp hdiv)
    have ha : a ≠ 0 := (ZMod.natCast_eq_zero_iff q p).not.mpr hnot
    have hq : a ^ r = -1 := by
      have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdiv
      have h1 : (1 : ZMod p) + a ^ r = 0 := by
        simpa [a, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
      exact eq_neg_of_add_eq_zero_right h1
    have hne0 : orderOf a ≠ 0 := by
      intro hz
      have hpow : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
      have hpos : 0 < p - 1 := by
        have h2 : 2 ≤ p := hp.two_le
        omega
      exact (orderOf_eq_zero_iff'.mp hz) (p - 1) hpos hpow
    have h2r : orderOf a ∣ 2 * r := by
      rw [orderOf_dvd_iff_pow_eq_one]
      calc
        a ^ (2 * r) = a ^ (r * 2) := by rw [Nat.mul_comm]
        _ = (a ^ r) ^ 2 := by rw [pow_mul]
        _ = (-1 : ZMod p) ^ 2 := by rw [hq]
        _ = 1 := by ring
    have hnorr : ¬ orderOf a ∣ r := by
      intro hd
      have h1 : a ^ r = 1 := (orderOf_dvd_iff_pow_eq_one).mp hd
      exact hsign (by rw [← hq, h1])
    exact ⟨hne0, h2r, hnorr⟩
  · intro h
    rcases h with ⟨hne0, h2r, hnorr⟩
    have hsq : (a ^ r) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm]
      exact (orderOf_dvd_iff_pow_eq_one).mp h2r
    have hfac : (a ^ r - 1) * (a ^ r + 1) = 0 := by
      have : (a ^ r) ^ 2 - 1 = 0 := by rw [hsq, sub_self]
      convert this using 1
      ring
    rcases mul_eq_zero.mp hfac with h | h
    · have h1 : a ^ r = 1 := by
        have := sub_eq_zero.mp h
        exact this
      exact hnorr ((orderOf_dvd_iff_pow_eq_one).mpr h1)
    · have hneg : a ^ r = -1 := by
        have h' : a ^ r + 1 = 0 := h
        exact eq_neg_of_add_eq_zero_left h'
      have h0 : (1 : ZMod p) + a ^ r = 0 := by
        rw [hneg]
        ring
      have hnat : ((1 + q ^ r : ℕ) : ZMod p) = 0 := by
        simpa [a, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
      exact (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mp hnat
