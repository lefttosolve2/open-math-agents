import OMAStatements.S_mse_2636549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2636549.main := by
  intro p a hp hp2 x h
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ) ^ a ∣ (x - 1) * (x + 1) := by
    rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
    exact h.symm.dvd
  have hnot : ¬ ((p : ℤ) ∣ x - 1 ∧ (p : ℤ) ∣ x + 1) := by
    rintro ⟨h1, h2⟩
    have h3 : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      rwa [show x + 1 - (x - 1) = 2 by ring] at this
    have h3' : p ∣ 2 := by exact_mod_cast h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3')
  by_cases hx : (p : ℤ) ∣ x + 1
  · have hnx : ¬ (p : ℤ) ∣ x - 1 := fun h1 => hnot ⟨h1, hx⟩
    have hcop : IsCoprime ((p : ℤ) ^ a) (x - 1) := IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpz).mpr hnx)
    have hdv : (p : ℤ) ^ a ∣ x + 1 := hcop.dvd_of_dvd_mul_left hd
    right
    rw [Int.modEq_iff_dvd, show -1 - x = -(x + 1) by ring]
    exact (dvd_neg).mpr hdv
  · have hcop : IsCoprime ((p : ℤ) ^ a) (x + 1) := IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpz).mpr hx)
    have hdv : (p : ℤ) ^ a ∣ x - 1 := hcop.dvd_of_dvd_mul_right hd
    left
    rw [Int.modEq_iff_dvd, show 1 - x = -(x - 1) by ring]
    exact (dvd_neg).mpr hdv
