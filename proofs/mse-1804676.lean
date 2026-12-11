import OMAStatements.S_mse_1804676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1804676.main := by
  intro n
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro h h11
    have h11' : (11 : ℤ) ∣ 5 * n - 23 := by omega
    have hu := Int.isUnit_iff.mp (h.isUnit_of_dvd' h11 h11')
    omega
  · intro h
    have hp : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    obtain ⟨s, t, hst⟩ := hp.coprime_iff_not_dvd.mpr h
    exact ⟨t + 5 * s, -2 * s, by linear_combination hst⟩
