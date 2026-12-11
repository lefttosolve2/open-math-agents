import OMAStatements.S_mse_327742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_327742.main := by
  intro p k x hp _ h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ) ^ k ∣ x * (x - 1) := by
    have := h.symm.dvd
    rwa [show x ^ 2 - x = x * (x - 1) by ring] at this
  by_cases hx : (p : ℤ) ∣ x
  · left
    have hn : ¬ (p : ℤ) ∣ x - 1 := by
      intro h1
      have h2 : (p : ℤ) ∣ 1 := by
        have := dvd_sub hx h1
        rwa [show x - (x - 1) = 1 by ring] at this
      exact hpZ.not_dvd_one h2
    have hc : IsCoprime ((p : ℤ) ^ k) (x - 1) := ((hpZ.coprime_iff_not_dvd).mpr hn).pow_left
    exact Int.modEq_zero_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hd)
  · right
    have hc : IsCoprime ((p : ℤ) ^ k) x := ((hpZ.coprime_iff_not_dvd).mpr hx).pow_left
    exact (Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left hd)).symm
