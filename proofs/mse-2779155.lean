import OMAStatements.S_mse_2779155
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2779155.main := by
  intro m n p
  have h3 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) ∣ Polynomial.X ^ 3 - 1 :=
    ⟨Polynomial.X - 1, by ring⟩
  have hk : ∀ k : ℕ, (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) ∣ Polynomial.X ^ (3 * k) - 1 := by
    intro k
    refine h3.trans ?_
    have := sub_dvd_pow_sub_pow (Polynomial.X ^ 3 : Polynomial ℝ) 1 k
    rwa [one_pow, ← pow_mul] at this
  have e : (Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * n + 1) + Polynomial.X ^ (3 * p + 2) : Polynomial ℝ)
      = (Polynomial.X ^ (3 * m) - 1) + Polynomial.X * (Polynomial.X ^ (3 * n) - 1)
        + Polynomial.X ^ 2 * (Polynomial.X ^ (3 * p) - 1) + (Polynomial.X ^ 2 + Polynomial.X + 1) := by ring
  rw [e]
  exact dvd_add (dvd_add (dvd_add (hk m) (dvd_mul_of_dvd_right (hk n) _)) (dvd_mul_of_dvd_right (hk p) _)) dvd_rfl
