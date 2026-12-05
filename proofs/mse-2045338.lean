import OMAStatements.S_mse_2045338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2045338.main := by
  intro n
  have e : (5 * (n : ℝ) + 2) = ((5 * n + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e, irrational_sqrt_natCast_iff]
  rintro ⟨m, hm⟩
  have h1 : (m * m) % 5 = 2 := by omega
  have h5 := Nat.mod_lt m (show 5 > 0 by norm_num)
  rw [Nat.mul_mod] at h1
  generalize m % 5 = r at h1 h5
  interval_cases r <;> omega
