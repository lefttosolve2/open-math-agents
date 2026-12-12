import OMAStatements.S_mse_686044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_686044.main := by
  intro n f A P hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hk : ∀ k : ℕ, (P⁻¹ * A * P) ^ k = P⁻¹ * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [Matrix.nonsing_inv_mul P hP]
    | succ k ih =>
      rw [pow_succ (P⁻¹ * A * P), ih, pow_succ A]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, hPP, Matrix.one_mul]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hk, ← Algebra.smul_def,
      ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul]
