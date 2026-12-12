import OMAStatements.S_mse_596074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_596074.main := by
  intro n
  have red : ∀ m : ℤ, (∀ r : ℤ, 0 ≤ r → r < m → m ∣ r ^ 13 - r) → 0 < m → m ∣ n ^ 13 - n := by
    intro m hr hm
    have hmod : n % m ≡ n [ZMOD m] := Int.mod_modEq n m
    have h1 : (n % m) ^ 13 - n % m ≡ n ^ 13 - n [ZMOD m] := (hmod.pow 13).sub hmod
    have h2 := hr (n % m) (Int.emod_nonneg n hm.ne') (Int.emod_lt_of_pos n hm)
    have h3 := dvd_add (Int.modEq_iff_dvd.mp h1) h2
    rwa [sub_add_cancel] at h3
  have d2 : (2 : ℤ) ∣ n ^ 13 - n := red 2 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d3 : (3 : ℤ) ∣ n ^ 13 - n := red 3 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d5 : (5 : ℤ) ∣ n ^ 13 - n := red 5 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d7 : (7 : ℤ) ∣ n ^ 13 - n := red 7 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d13 : (13 : ℤ) ∣ n ^ 13 - n := red 13 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have c1 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have c2 : IsCoprime ((2 : ℤ) * 3) 5 := ⟨1, -1, by norm_num⟩
  have c3 : IsCoprime ((2 : ℤ) * 3 * 5) 7 := ⟨-3, 13, by norm_num⟩
  have c4 : IsCoprime ((2 : ℤ) * 3 * 5 * 7) 13 := ⟨-6, 97, by norm_num⟩
  rw [show (2730 : ℤ) = 2 * 3 * 5 * 7 * 13 by norm_num]
  exact c4.mul_dvd (c3.mul_dvd (c2.mul_dvd (c1.mul_dvd d2 d3) d5) d7) d13
