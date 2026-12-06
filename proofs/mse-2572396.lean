import OMAStatements.S_mse_2572396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2572396.main := by
  intro m n q s
  have h4 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣ Polynomial.X ^ 4 - 1 := ⟨Polynomial.X - 1, by ring⟩
  have hk : ∀ k : ℕ, (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣ Polynomial.X ^ (4 * k) - 1 :=
    fun k => h4.trans (pow_one_sub_dvd_pow_mul_sub_one _ 4 k)
  have e : (Polynomial.X ^ (4 * m + 3) + Polynomial.X ^ (4 * n + 2) + Polynomial.X ^ (4 * q + 1) + Polynomial.X ^ (4 * s) : Polynomial ℤ) = Polynomial.X ^ 3 * (Polynomial.X ^ (4 * m) - 1) + Polynomial.X ^ 2 * (Polynomial.X ^ (4 * n) - 1) + Polynomial.X * (Polynomial.X ^ (4 * q) - 1) + (Polynomial.X ^ (4 * s) - 1) + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by ring
  rw [e]
  exact dvd_add (dvd_add (dvd_add (dvd_add ((hk m).mul_left _) ((hk n).mul_left _)) ((hk q).mul_left _)) (hk s)) (dvd_refl _)
