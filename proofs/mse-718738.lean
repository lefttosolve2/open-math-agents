import OMAStatements.S_mse_718738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_718738.main := by
  intro a b _ h
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * a + v * b = 1 := ⟨Int.gcdA a b, Int.gcdB a b, by have := Int.gcd_eq_gcd_ab a b; rw [h] at this; push_cast at this; linarith⟩
  have hg1 : ((Int.gcd (a - b) (a + b) : ℕ) : ℤ) ∣ a - b := by first | exact Int.gcd_dvd_left _ _ | exact Int.gcd_dvd_left
  have hg2 : ((Int.gcd (a - b) (a + b) : ℕ) : ℤ) ∣ a + b := by first | exact Int.gcd_dvd_right _ _ | exact Int.gcd_dvd_right
  have e : (2 : ℤ) = u * ((a - b) + (a + b)) + v * ((a + b) - (a - b)) := by linear_combination (-2) * huv
  have h2 : ((Int.gcd (a - b) (a + b) : ℕ) : ℤ) ∣ 2 := by
    have h' := dvd_add (Dvd.dvd.mul_left (dvd_add hg1 hg2) u) (Dvd.dvd.mul_left (dvd_sub hg2 hg1) v)
    rw [← e] at h'
    exact h'
  have h2' : Int.gcd (a - b) (a + b) ∣ 2 := by exact_mod_cast h2
  rcases (Nat.dvd_prime Nat.prime_two).mp h2' with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
