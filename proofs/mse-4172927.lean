import OMAStatements.S_mse_4172927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4172927.main := by
  intro a b c _ _
  have sq : ∀ m : ℤ, 0 < m → ∀ x : ℤ, x ^ 2 % m = (x % m) ^ 2 % m := by
    intro m _ x
    exact (Int.mod_modEq x m).symm.pow 2
  have sq3 : ∀ x : ℤ, x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
    intro x
    rw [sq 3 (by norm_num)]
    have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
    generalize x % 3 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  have sq4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    rw [sq 4 (by norm_num)]
    have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
    have h1 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
    generalize x % 4 = r at h0 h1 ⊢
    interval_cases r <;> norm_num
  have ha3 := sq3 a
  have hb3 := sq3 b
  have hc3 := sq3 c
  have ha4 := sq4 a
  have hb4 := sq4 b
  have hc4 := sq4 c
  generalize (a : ℤ) ^ 2 = A at ha3 ha4 ⊢
  generalize (b : ℤ) ^ 2 = B at hb3 hb4 ⊢
  generalize (c : ℤ) ^ 2 = C at hc3 hc4 ⊢
  have k3 : (3 : ℤ) ∣ A - B ∨ (3 : ℤ) ∣ A - C ∨ (3 : ℤ) ∣ B - C := by omega
  have k4 : (4 : ℤ) ∣ A - B ∨ (4 : ℤ) ∣ A - C ∨ (4 : ℤ) ∣ B - C := by omega
  have h3 : (3 : ℤ) ∣ (A - B) * (A - C) * (B - C) := by
    rcases k3 with h | h | h
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
    · exact Dvd.dvd.mul_left h _
  have h4 : (4 : ℤ) ∣ (A - B) * (A - C) * (B - C) := by
    rcases k4 with h | h | h
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
    · exact Dvd.dvd.mul_left h _
  generalize (A - B) * (A - C) * (B - C) = Q at h3 h4 ⊢
  omega
