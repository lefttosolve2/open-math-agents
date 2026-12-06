import OMAStatements.S_mo_350445
import Mathlib

open Matrix OMA.S_mo_350445

theorem OMA.detD (s : ℕ) :
    (fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s)).det = 1 := by
  have hE : (fromBlocks (1 : Matrix (Fin s) (Fin s) ℤ) (0 : Matrix (Fin s) (Fin s) ℤ) (1 : Matrix (Fin s) (Fin s) ℤ) (1 : Matrix (Fin s) (Fin s) ℤ)).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have h := det_mul (fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s))
    (fromBlocks (1 : Matrix (Fin s) (Fin s) ℤ) (0 : Matrix (Fin s) (Fin s) ℤ) (1 : Matrix (Fin s) (Fin s) ℤ) (1 : Matrix (Fin s) (Fin s) ℤ))
  rw [hE, mul_one] at h
  rw [← h, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul]
  rw [det_fromBlocks_one₁₁]
  simp

theorem OMA.key {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℤ) :
    (expanded A).det = (A * upperOnes s * A.transpose).det := by
  have h1 : fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s) *
      fromBlocks (upperOnes s) (-1) 1 0 = 1 := by
    rw [fromBlocks_multiply]; simp [← fromBlocks_one]
  have h2 : fromBlocks (upperOnes s) (-1) 1 0 *
      fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s) = 1 := by
    rw [fromBlocks_multiply]; simp [← fromBlocks_one]
  letI : Invertible (fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s)) :=
    ⟨fromBlocks (upperOnes s) (-1) 1 0, h2, h1⟩
  unfold expanded
  rw [det_fromBlocks₂₂, OMA.detD]
  have hi : ⅟(fromBlocks (0 : Matrix (Fin s) (Fin s) ℤ) 1 (-1) (upperOnes s)) =
      fromBlocks (upperOnes s) (-1) 1 0 := invOf_eq_right_inv h1
  rw [hi, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_350445.main := by
  intro n m lam _ _
  refine ⟨?_, OMA.key _⟩
  simp only [sppViaStembridge, OMA.key]
