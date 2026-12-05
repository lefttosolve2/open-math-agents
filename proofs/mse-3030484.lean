import OMAStatements.S_mse_3030484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3030484.main := by
  intro a b ha hb ⟨k, hk⟩
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hq : (a : ℚ) * (a + 1) + b * (b + 1) = k * (a * b) := by
    rw [← hk]
    field_simp
  have hz : (a : ℤ) * (a + 1) + b * (b + 1) = k * (a * b) := by exact_mod_cast hq
  obtain ⟨x, hx⟩ : ((Nat.gcd a b : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  obtain ⟨y, hy⟩ : ((Nat.gcd a b : ℕ) : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hsum : (a : ℤ) + b = k * a * b - a ^ 2 - b ^ 2 := by linear_combination hz
  have hdvd : ((Nat.gcd a b : ℕ) : ℤ) ^ 2 ∣ (a : ℤ) + b := ⟨k * x * y - x ^ 2 - y ^ 2, by rw [hsum, hx, hy]; ring⟩
  have hpos : (0 : ℤ) < a + b := by omega
  have hle := Int.le_of_dvd hpos hdvd
  have hle' : ((Nat.gcd a b : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) + b := by exact_mod_cast hle
  rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.gcd a b))]
  exact Real.sqrt_le_sqrt hle'
