import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p q r hp hne heven hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := q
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
  have hnot : ¬ p ∣ q := by
    intro hdvd
    have hqr : p ∣ q ^ r := dvd_pow hdvd (Nat.ne_of_gt hr)
    exact hp.not_dvd_one ((Nat.dvd_add_left hqr).mp hdiv)
  have ha : a ≠ 0 := (ZMod.natCast_eq_zero_iff q p).not.mpr hnot
  have htwo : 2 ∣ r := Even.two_dvd heven
  have hs : r = 2 * (r / 2) := (Nat.mul_div_cancel' htwo).symm
  let s := r / 2
  let x : ZMod p := a ^ s
  have hx2 : x ^ 2 = -1 := by
    have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdiv
    have h1 : (1 : ZMod p) + a ^ r = 0 := by
      simpa [a, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h0
    have hrpow : a ^ r = -1 := eq_neg_of_add_eq_zero_right h1
    have hxs : x ^ 2 = a ^ r := by
      calc
        x ^ 2 = (a ^ s) ^ 2 := rfl
        _ = a ^ (s * 2) := by rw [pow_mul]
        _ = a ^ (2 * s) := by rw [Nat.mul_comm]
        _ = a ^ r := by rw [hs]
    exact hxs.trans hrpow
  have hx4 : x ^ 4 = 1 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by rw [pow_mul]
      _ = (-1 : ZMod p) ^ 2 := by rw [hx2]
      _ = 1 := by ring
  have hx0 : x ≠ 0 := pow_ne_zero s ha
  have hne0 : orderOf x ≠ 0 := by
    intro hz
    exact (orderOf_eq_zero_iff'.mp hz) 4 (by decide) hx4
  have hdvd4 : orderOf x ∣ 4 := (orderOf_dvd_iff_pow_eq_one).mpr hx4
  have hnot2 : ¬ orderOf x ∣ 2 := by
    intro hd
    exact hsign (hx2.symm.trans ((orderOf_dvd_iff_pow_eq_one).mp hd))
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hpos : 0 < orderOf x := by omega
  have hord : orderOf x = 4 := by
    interval_cases h : orderOf x
    · omega
    · exact absurd (by decide : 1 ∣ 2) (hnot2)
    · exact absurd (by decide : 2 ∣ 2) (hnot2)
    · have : ¬ 3 ∣ 4 := by decide
      exact absurd hdvd4 this
    · rfl
  have hcard : 4 ∣ p - 1 := by
    simpa [hord] using (ZMod.orderOf_dvd_card_sub_one hx0)
  obtain ⟨k, hk⟩ := hcard
  have hp1 : p = 4 * k + 1 := by omega
  rw [hp1, Nat.add_mod, Nat.mul_mod_left, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
