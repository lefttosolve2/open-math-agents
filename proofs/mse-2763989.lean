import OMAStatements.S_mse_2763989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2763989.main := by
  intro p n x hp hp2 h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ) ^ n ∣ (x - 1) * (x + 1) := by
    have := h.symm.dvd
    rwa [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] at this
  by_cases hx : (p : ℤ) ∣ x - 1
  · left
    have hn : ¬ (p : ℤ) ∣ x + 1 := by
      intro h1
      have h2 : (p : ℤ) ∣ 2 := by
        have := dvd_sub h1 hx
        rwa [show x + 1 - (x - 1) = 2 by ring] at this
      have h2' : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
    have hc : IsCoprime ((p : ℤ) ^ n) (x + 1) := ((hpZ.coprime_iff_not_dvd).mpr hn).pow_left
    exact (Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hd)).symm
  · right
    have hc : IsCoprime ((p : ℤ) ^ n) (x - 1) := ((hpZ.coprime_iff_not_dvd).mpr hx).pow_left
    have h3 := hc.dvd_of_dvd_mul_left hd
    exact (Int.modEq_iff_dvd.mpr (by rwa [show x + 1 = x - -1 by ring] at h3)).symm
