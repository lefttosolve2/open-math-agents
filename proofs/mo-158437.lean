import OMAStatements.S_mo_158437
import Mathlib

-- Problem: How to write this result (successive Schur complements compose nicely) (MathOverflow 158437)


theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K _ n A B C D E F G H I hA hI
  have hA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hS : (I - G * A⁻¹ * C) * (I - G * A⁻¹ * C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hI
  have hX : Matrix.fromBlocks A C G I *
      Matrix.fromBlocks (A⁻¹ + A⁻¹ * C * (I - G * A⁻¹ * C)⁻¹ * G * A⁻¹)
        (-(A⁻¹ * C * (I - G * A⁻¹ * C)⁻¹)) (-((I - G * A⁻¹ * C)⁻¹ * G * A⁻¹))
        (I - G * A⁻¹ * C)⁻¹ = 1 := by
    generalize A⁻¹ = Ai at *
    generalize (I - G * Ai * C)⁻¹ = Si at *
    rw [sub_mul] at hS
    have h2 : G * Ai * C * Si = I * Si - 1 := by rw [← hS]; abel
    have h3 : G * Ai * C * Si * G * Ai = I * Si * G * Ai - G * Ai := by
      rw [h2]; noncomm_ring
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [mul_add, mul_neg, ← mul_assoc, hA', one_mul]; abel
    · simp only [mul_neg, ← mul_assoc, hA', one_mul]; abel
    · simp only [mul_add, mul_neg, ← mul_assoc, h3]; abel
    · simp only [mul_neg, ← mul_assoc]; rw [← hS]; abel
  rw [Matrix.inv_eq_right_inv hX, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  noncomm_ring
