import OMAStatements.S_mse_3159245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3159245.main := by
  intro x hx
  have h3 : ¬ (3 : ℤ) ∣ x := by
    intro h
    have := Int.dvd_gcd (c := 3) (by exact_mod_cast h) (by norm_num : ((3 : ℕ) : ℤ) ∣ 21)
    rw [hx] at this
    norm_num at this
  have h7 : ¬ (7 : ℤ) ∣ x := by
    intro h
    have := Int.dvd_gcd (c := 7) (by exact_mod_cast h) (by norm_num : ((7 : ℕ) : ℤ) ∣ 21)
    rw [hx] at this
    norm_num at this
  have hm : (x ^ 6 - 1) % 63 = ((x % 63) ^ 6 - 1) % 63 := ((Int.mod_modEq x 63).symm.pow 6).sub_right 1
  have h0 := Int.emod_nonneg x (by norm_num : (63 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 63)
  have h3' : ¬ (3 : ℤ) ∣ x % 63 := by omega
  have h7' : ¬ (7 : ℤ) ∣ x % 63 := by omega
  rw [Int.dvd_iff_emod_eq_zero, hm]
  generalize x % 63 = r at h0 h1 h3' h7' ⊢
  interval_cases r <;> first | omega | norm_num
