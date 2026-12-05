import OMAStatements.S_mse_109876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_109876.main := by
  intro n _
  have h1 := Int.gcd_dvd_left (a := n ^ 3 + 1) (b := n ^ 2 + 2)
  have h2 := Int.gcd_dvd_right (a := n ^ 3 + 1) (b := n ^ 2 + 2)
  generalize Int.gcd (n ^ 3 + 1) (n ^ 2 + 2) = g at h1 h2 ⊢
  have h9 : (g : ℤ) ∣ 9 := by
    have e : (9 : ℤ) = 4 * (n ^ 2 + 2) - (2 * n + 1) * (n * (n ^ 2 + 2) - (n ^ 3 + 1)) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h2 4) (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right h2 n) h1) _)
  have h9' : g ∣ 9 := by exact_mod_cast h9
  have : g ≤ 9 := Nat.le_of_dvd (by norm_num) h9'
  interval_cases g <;> omega
