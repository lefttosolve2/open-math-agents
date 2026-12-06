import OMAStatements.S_mo_299949
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  have hdiag : ∀ (W : Matrix (Fin n) (Fin r) ℂ) (i : Fin n),
      (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i =
        ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
    intro W i
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    simp only [RCLike.star_def]
    ring
  constructor
  · rintro ⟨W, hW1, hW2, hWd⟩
    refine ⟨Bᴴ * W, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Wᴴ * B * (Bᴴ * W) = Wᴴ * (B * Bᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * Wᴴ) * W := by rw [hW2]
        _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hW1, Matrix.one_mul]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Bᴴ * W * (Wᴴ * B) = Bᴴ * (W * Wᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (B * Bᴴ) * B := by rw [hW2]
        _ = (Bᴴ * B) * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.one_mul]
    · have hBU : B * (Bᴴ * W) = W := by
        rw [← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, hW1, Matrix.mul_one]
      intro i
      rw [hBU]
      have := hWd i
      rw [hdiag] at this
      exact_mod_cast this.symm
  · rintro ⟨U, hU1, hU2, hUd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB,
        Matrix.one_mul, hU1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2,
        Matrix.one_mul]
    · intro i
      rw [hdiag, hUd i]
