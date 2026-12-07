import OMAStatements.S_mse_4257980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4257980.main := by
  intro n hn
  have e : ((n : ℝ) ^ 2 + 1) = ((n ^ 2 + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, irrational_sqrt_natCast_iff]
  rintro ⟨m, hm⟩
  have h1 : n < m := by nlinarith
  have h2 : m < n + 1 := by nlinarith
  omega
