import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro p q r hp hne hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := q
  have hsign : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h0 : (0 : ZMod p) = (1 : ZMod p) + 1 := by
      simpa using congrArg (fun x : ZMod p => x + 1) h
    have htwo : (2 : ZMod p) = (1 : ZMod p) + 1 := by
      calc
        (2 : ZMod p) = ((1 + 1 : ℕ) : ZMod p) := by rfl
        _ = (1 : ZMod p) + ((1 : ℕ) : ZMod p) := by rw [Nat.cast_add]
        _ = (1 : ZMod p) + 1 := by rw [Nat.cast_one]
    have h2 : (2 : ZMod p) = 0 := htwo.trans h0.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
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
  have hrpow : a ^ r = -1 := by
    have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdiv
    have h1 : (1 : ZMod p) + a ^ r = 0 := by
      simpa [a, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
    exact eq_neg_of_add_eq_zero_right h1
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
  have h2r0 : 2 * r ≠ 0 := mul_ne_zero (by decide) (Nat.ne_of_gt hr)
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  have hle := (Nat.factorization_prime_le_iff_dvd hord0 h2r0).mpr hdvd2
  have hmul : (2 * r).factorization = (2 : ℕ).factorization + r.factorization :=
    Nat.factorization_mul (by decide) hr0
  have hone : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have hle2 : (orderOf a).factorization 2 ≤ r.factorization 2 + 1 := by
    have := hle 2 Nat.prime_two
    rwa [hmul, Finsupp.add_apply, hone, add_comm] at this
  have hgt : r.factorization 2 < (orderOf a).factorization 2 := by
    by_contra hbad
    have hle' : (orderOf a).factorization 2 ≤ r.factorization 2 := Nat.not_lt.mp hbad
    have hall : ∀ t : ℕ, t.Prime → (orderOf a).factorization t ≤ r.factorization t := by
      intro t ht
      by_cases ht2 : t = 2
      · simpa [ht2] using hle'
      · have hlt : 2 < t := by
          have h2 : 2 ≤ t := ht.two_le
          omega
        have hzero : (2 : ℕ).factorization t = 0 := Nat.factorization_eq_zero_of_lt hlt
        have := hle t ht
        rwa [hmul, Finsupp.add_apply, hzero, zero_add] at this
    exact hnotr ((Nat.factorization_prime_le_iff_dvd hord0 hr0).mp hall)
  have hval : (orderOf a).factorization 2 = r.factorization 2 + 1 := by omega
  have hpow : 2 ^ (r.factorization 2 + 1) ∣ orderOf a :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hord0).mpr (le_of_eq hval.symm)
  rw [← Nat.factorization_def r Nat.prime_two]
  exact dvd_trans hpow hcard
