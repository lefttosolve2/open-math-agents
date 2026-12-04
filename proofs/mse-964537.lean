import OMAStatements.S_mse_964537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_964537.main := by
  intro a b hab
  have h1 : ((Int.gcd (4 * a + b) (a + 2 * b) : ℕ) : ℤ) ∣ 4 * a + b := by apply Int.gcd_dvd_left
  have h2 : ((Int.gcd (4 * a + b) (a + 2 * b) : ℕ) : ℤ) ∣ a + 2 * b := by apply Int.gcd_dvd_right
  generalize Int.gcd (4 * a + b) (a + 2 * b) = d at h1 h2 ⊢
  obtain ⟨u, v, huv⟩ := hab
  have h7 : (d : ℤ) ∣ 7 := by
    have e : (7 : ℤ) = (2 * u - v) * (4 * a + b) + (4 * v - u) * (a + 2 * b) := by
      linear_combination (-7 : ℤ) * huv
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have h7' : d ∣ 7 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h7)
  exact (Nat.dvd_prime (by norm_num)).mp h7'
