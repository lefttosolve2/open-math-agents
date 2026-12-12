import OMAStatements.S_mse_2467327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2467327.main := by
  intro a b h
  have red : ∀ p : ℤ, 0 < p → (∀ r s : ℤ, 0 ≤ r → r < p → 0 ≤ s → s < p → p ∣ r ^ 2 + s ^ 2 → p ∣ r ∧ p ∣ s) →
      ∀ x y : ℤ, p ∣ x ^ 2 + y ^ 2 → p ∣ x ∧ p ∣ y := by
    intro p hp H x y hxy
    have hx0 := Int.emod_nonneg x hp.ne'
    have hx1 := Int.emod_lt_of_pos x hp
    have hy0 := Int.emod_nonneg y hp.ne'
    have hy1 := Int.emod_lt_of_pos y hp
    have hm : (x ^ 2 + y ^ 2) % p = ((x % p) ^ 2 + (y % p) ^ 2) % p :=
      ((Int.mod_modEq x p).symm.pow 2).add ((Int.mod_modEq y p).symm.pow 2)
    have h' : p ∣ (x % p) ^ 2 + (y % p) ^ 2 := by
      rw [Int.dvd_iff_emod_eq_zero, ← hm]
      exact Int.emod_eq_zero_of_dvd hxy
    obtain ⟨d1, d2⟩ := H _ _ hx0 hx1 hy0 hy1 h'
    have e1 : x % p = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hx0 hx1 d1
    have e2 : y % p = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hy0 hy1 d2
    exact ⟨Int.dvd_of_emod_eq_zero e1, Int.dvd_of_emod_eq_zero e2⟩
  obtain ⟨a3, b3⟩ := red 3 (by norm_num)
    (by intro r s h0 h1 h2 h3 h; interval_cases r <;> interval_cases s <;> revert h <;> norm_num) a b
    (dvd_trans ⟨7, by norm_num⟩ h)
  obtain ⟨a7, b7⟩ := red 7 (by norm_num)
    (by intro r s h0 h1 h2 h3 h; interval_cases r <;> interval_cases s <;> revert h <;> norm_num) a b
    (dvd_trans ⟨3, by norm_num⟩ h)
  have c : IsCoprime (3 : ℤ) 7 := ⟨-2, 1, by norm_num⟩
  obtain ⟨x, rfl⟩ : (21 : ℤ) ∣ a := by rw [show (21 : ℤ) = 3 * 7 by norm_num]; exact c.mul_dvd a3 a7
  obtain ⟨y, rfl⟩ : (21 : ℤ) ∣ b := by rw [show (21 : ℤ) = 3 * 7 by norm_num]; exact c.mul_dvd b3 b7
  exact ⟨x ^ 2 + y ^ 2, by ring⟩
