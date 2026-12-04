import OMAStatements.S_mse_2314727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2314727.main := by
  intro n
  have h1 := Nat.gcd_dvd_left (n ^ 2 + 20) ((n + 1) ^ 2 + 20)
  have h2 := Nat.gcd_dvd_right (n ^ 2 + 20) ((n + 1) ^ 2 + 20)
  generalize Nat.gcd (n ^ 2 + 20) ((n + 1) ^ 2 + 20) = d at h1 h2 ⊢
  have e1 : (n + 1) ^ 2 + 20 = (n ^ 2 + 20) + (2 * n + 1) := by ring
  rw [e1] at h2
  have h3 : d ∣ 2 * n + 1 := (Nat.dvd_add_right h1).mp h2
  have e2 : (2 * n + 1) * (2 * n + 1) + 81 = 4 * (n ^ 2 + 20) + 2 * (2 * n + 1) := by ring
  have h4 : d ∣ (2 * n + 1) * (2 * n + 1) + 81 := by
    rw [e2]
    exact dvd_add (dvd_mul_of_dvd_right h1 4) (dvd_mul_of_dvd_right h3 2)
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h3 _)).mp h4
