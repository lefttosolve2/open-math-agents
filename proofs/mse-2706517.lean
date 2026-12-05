import OMAStatements.S_mse_2706517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2706517.main := by
  intro m n hm hn
  have key : ∀ x : ℤ, Int.gcd x 15 = 1 → (15 : ℤ) ∣ x ^ 4 - 1 := by
    intro x hx
    have h3 : ¬ (3 : ℤ) ∣ x := by
      intro h
      have := Int.dvd_gcd (c := 3) (by exact_mod_cast h) (by norm_num : ((3 : ℕ) : ℤ) ∣ 15)
      rw [hx] at this
      norm_num at this
    have h5 : ¬ (5 : ℤ) ∣ x := by
      intro h
      have := Int.dvd_gcd (c := 5) (by exact_mod_cast h) (by norm_num : ((5 : ℕ) : ℤ) ∣ 15)
      rw [hx] at this
      norm_num at this
    have hm' : (x ^ 4 - 1) % 15 = ((x % 15) ^ 4 - 1) % 15 := ((Int.mod_modEq x 15).symm.pow 4).sub_right 1
    have h0 := Int.emod_nonneg x (by norm_num : (15 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 15)
    have h3' : ¬ (3 : ℤ) ∣ x % 15 := by omega
    have h5' : ¬ (5 : ℤ) ∣ x % 15 := by omega
    rw [Int.dvd_iff_emod_eq_zero, hm']
    generalize x % 15 = r at h0 h1 h3' h5' ⊢
    interval_cases r <;> first | omega | norm_num
  right
  have := dvd_sub (key m hm) (key n hn)
  rwa [sub_sub_sub_cancel_right] at this
