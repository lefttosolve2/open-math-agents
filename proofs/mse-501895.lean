import OMAStatements.S_mse_501895
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_501895.main := by
  intro n hg
  have h2 : ¬ (2 : ℤ) ∣ n := fun h => by
    have := Int.dvd_gcd h (by norm_num : (2 : ℤ) ∣ 6)
    rw [hg] at this
    norm_num at this
  have h3 : ¬ (3 : ℤ) ∣ n := fun h => by
    have := Int.dvd_gcd h (by norm_num : (3 : ℤ) ∣ 6)
    rw [hg] at this
    norm_num at this
  have h12 : n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 := by omega
  apply Int.dvd_of_emod_eq_zero
  rcases h12 with h | h | h | h <;> simp [pow_two, Int.sub_emod, Int.mul_emod, h]
