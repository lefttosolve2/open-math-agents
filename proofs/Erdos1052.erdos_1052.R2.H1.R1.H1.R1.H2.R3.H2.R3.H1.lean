import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3.H1 := by
  intro p r hp hne hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (2 : ℕ)
  have hsign : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by simpa using congrArg (fun x : ZMod p => x + 1) h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h2 : p ∣ 2 := by simpa [hr0, pow_zero] using hdiv
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hnot : ¬ p ∣ 2 := fun hdvd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have ha : a ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hnot
  have hrpow : a ^ r = -1 := by
    have h0 : ((2 ^ r + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ r + 1) p).mpr hdiv
    have h1 : a ^ r + (1 : ZMod p) = 0 := by
      simpa [a, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
    exact eq_neg_of_add_eq_zero_left h1
  have hsq : a ^ (2 * r) = 1 := by
    calc
      a ^ (2 * r) = a ^ (r * 2) := by rw [Nat.mul_comm]
      _ = (a ^ r) ^ 2 := by rw [pow_mul]
      _ = (-1 : ZMod p) ^ 2 := by rw [hrpow]
      _ = 1 := by ring
  have hord0 : orderOf a ≠ 0 := by
    intro hz
    exact (orderOf_eq_zero_iff'.mp hz) (2 * r) (by omega) hsq
  have hdvd2 : orderOf a ∣ 2 * r := (orderOf_dvd_iff_pow_eq_one).mpr hsq
  have hnotr : ¬ orderOf a ∣ r := by
    intro hd
    exact hsign (hrpow.symm.trans ((orderOf_dvd_iff_pow_eq_one).mp hd))
  have hcard : orderOf a ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha
  refine ⟨hord0, hcard, hdvd2, hnotr⟩
