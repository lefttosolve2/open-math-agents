import OMAStatements.S_mse_2293476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2293476.main := by
  intro a b ha hd hab
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  have hk : 0 < k := by omega
  have hz : ((a : ℤ) + k) ∣ (k : ℤ) ^ 2 + 1 := by
    have h1 : (((a + k : ℕ) : ℤ)) ∣ ((a ^ 2 + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
    push_cast at h1
    have e : (k : ℤ) ^ 2 + 1 = (a ^ 2 + 1) - (a + k) * (a - k) := by ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_right _ _)
  have hn : a + k ∣ k ^ 2 + 1 := by exact_mod_cast hz
  have hle := Nat.le_of_dvd (by positivity) hn
  have hlt : a < k ^ 2 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      norm_num at hle
      omega
    · nlinarith
  have hlt' : (a : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hlt
  have e : ((a + k : ℕ) : ℝ) - a = k := by push_cast; ring
  rw [e, Real.sqrt_lt' (by exact_mod_cast hk)]
  exact hlt'
