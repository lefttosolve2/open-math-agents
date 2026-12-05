import OMAStatements.S_mo_299949
import Mathlib

open Matrix

lemma OMA.key299949 (n r : ℕ) (W : Matrix (Fin n) (Fin r) ℂ) (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i
      = ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul]
  have h : W i j * (lam j : ℂ) * (starRingEnd ℂ) (W i j)
      = (lam j : ℂ) * (W i j * (starRingEnd ℂ) (W i j)) := by ring
  rw [h, Complex.mul_conj]

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hW3⟩
    have hBU : B * (Bᴴ * W) = W := by
      rw [← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, hW1, Matrix.mul_one]
    refine ⟨Bᴴ * W, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hBU, hW1]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Bᴴ * W * (Wᴴ * B) = Bᴴ * (W * Wᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (B * Bᴴ) * B := by rw [hW2]
        _ = (Bᴴ * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one]
    · intro i
      rw [hBU]
      have h3 := hW3 i
      rw [OMA.key299949] at h3
      exact (Complex.ofReal_injective h3).symm
  · rintro ⟨U, hU1, hU2, hU3⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul]
      calc Uᴴ * Bᴴ * (B * U) = Uᴴ * (Bᴴ * B) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one, hU1]
    · rw [Matrix.conjTranspose_mul]
      calc B * U * (Uᴴ * Bᴴ) = B * (U * Uᴴ) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * Bᴴ := by rw [hU2, Matrix.mul_one]
    · intro i
      rw [OMA.key299949, hU3 i]
