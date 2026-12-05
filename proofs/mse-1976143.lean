import OMAStatements.S_mse_1976143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1976143.main := by
  intro a b h
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * a + v * b = 1 := ⟨Int.gcdA a b, Int.gcdB a b, by have := Int.gcd_eq_gcd_ab a b; rw [h] at this; push_cast at this; linarith⟩
  have hg1 : ((Int.gcd (a + 2 * b) (2 * a + b) : ℕ) : ℤ) ∣ a + 2 * b := by first | exact Int.gcd_dvd_left _ _ | exact Int.gcd_dvd_left
  have hg2 : ((Int.gcd (a + 2 * b) (2 * a + b) : ℕ) : ℤ) ∣ 2 * a + b := by first | exact Int.gcd_dvd_right _ _ | exact Int.gcd_dvd_right
  have e : (3 : ℤ) = u * (2 * (2 * a + b) - (a + 2 * b)) + v * (2 * (a + 2 * b) - (2 * a + b)) := by linear_combination (-3) * huv
  have h3 : ((Int.gcd (a + 2 * b) (2 * a + b) : ℕ) : ℤ) ∣ 3 := by
    have h' := dvd_add (Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left hg2 2) hg1) u) (Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left hg1 2) hg2) v)
    rw [← e] at h'
    exact h'
  have h3' : Int.gcd (a + 2 * b) (2 * a + b) ∣ 3 := by exact_mod_cast h3
  rcases (Nat.dvd_prime Nat.prime_three).mp h3' with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
