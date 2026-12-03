import OMAStatements.S_mse_2513736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2513736.main := by
  intro k
  have e1 : 2 * (1183 * (2 * k + 1)) ^ 2 + 29 * (1183 * (2 * k + 1)) + 65 = 26 * ((91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) + 1) := by ring
  have e2 : 1183 * (2 * k + 1) + 13 = 26 * (91 * k + 46) := by ring
  rw [e1, e2, Nat.gcd_mul_left]
  have hc : Nat.gcd ((91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) + 1) (91 * k + 46) = 1 := by
    have h1 := Nat.gcd_dvd_left ((91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) + 1) (91 * k + 46)
    have h2 := Nat.gcd_dvd_right ((91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) + 1) (91 * k + 46)
    have h3 : Nat.gcd ((91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) + 1) (91 * k + 46) ∣ (91 * k + 46) * (2 * (1183 * (2 * k + 1)) + 3) := Dvd.dvd.mul_right h2 _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h3).mp h1)
  simp [hc]
