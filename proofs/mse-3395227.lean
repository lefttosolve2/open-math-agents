import OMAStatements.S_mse_3395227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3395227.main := by
  intro n h
  have h13 : (13 : ℤ) ∣ (2 * n + 5) ^ 2 := by
    have e : (2 * n + 5) ^ 2 = 4 * (n ^ 2 + 5 * n + 16) - 13 * 3 := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans ⟨13, by norm_num⟩ h) 4) (dvd_mul_right 13 3)
  have hp : Prime (13 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow h13
  obtain ⟨m, hm⟩ := h
  have e : 676 * m - 169 * (k * k) = 39 := by
    linear_combination (-4) * hm + (2 * n + 5 + 13 * k) * hk
  generalize k * k = j at e
  omega
