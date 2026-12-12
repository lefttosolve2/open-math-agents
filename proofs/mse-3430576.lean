import OMAStatements.S_mse_3430576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3430576.main := by
  intro n
  have red : ∀ m : ℤ, (∀ r : ℤ, 0 ≤ r → r < m → m ∣ r ^ 91 - r ^ 7) → 0 < m → m ∣ n ^ 91 - n ^ 7 := by
    intro m hr hm
    have hmod : n % m ≡ n [ZMOD m] := Int.mod_modEq n m
    have h1 : (n % m) ^ 91 - (n % m) ^ 7 ≡ n ^ 91 - n ^ 7 [ZMOD m] := (hmod.pow 91).sub (hmod.pow 7)
    have h2 := hr (n % m) (Int.emod_nonneg n hm.ne') (Int.emod_lt_of_pos n hm)
    have h3 := dvd_add (Int.modEq_iff_dvd.mp h1) h2
    rwa [sub_add_cancel] at h3
  have d4 : (4 : ℤ) ∣ n ^ 91 - n ^ 7 := red 4 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d7 : (7 : ℤ) ∣ n ^ 91 - n ^ 7 := red 7 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have d13 : (13 : ℤ) ∣ n ^ 91 - n ^ 7 := red 13 (by intro r h0 h1; interval_cases r <;> norm_num) (by norm_num)
  have c1 : IsCoprime (4 : ℤ) 7 := ⟨2, -1, by norm_num⟩
  have c2 : IsCoprime ((4 : ℤ) * 7) 13 := ⟨-6, 13, by norm_num⟩
  rw [show (364 : ℤ) = 4 * 7 * 13 by norm_num]
  exact IsCoprime.mul_dvd c2 (IsCoprime.mul_dvd c1 d4 d7) d13
