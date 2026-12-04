import OMAStatements.S_mo_299949
import Mathlib

/-!
The diagonal entry `(W diag(λ) Wᴴ) i i` equals `∑ j, λ j * normSq (W i j)`.
Given `W`, the matrix `U = Bᴴ W` is unitary and `B U = W`, because `B Bᴴ = W Wᴴ`.
Conversely, given a unitary `U`, the frame `W = B U` satisfies `Wᴴ W = 1` and `W Wᴴ = B Bᴴ`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  have diag : ∀ (W : Matrix (Fin n) (Fin r) ℂ) (i : Fin n),
      (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i =
        ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
    intro W i
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.star_def]
    ring
  constructor
  · rintro ⟨W, hW1, hW2, hW3⟩
    have hBU : B * (Bᴴ * W) = W := by
      rw [← Matrix.mul_assoc, ← hW2, Matrix.mul_assoc, hW1, Matrix.mul_one]
    refine ⟨Bᴴ * W, ?_, ?_, fun i => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hBU, hW1]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W, hW2]
      simp only [← Matrix.mul_assoc, hB, Matrix.one_mul]
    · rw [hBU]
      exact Complex.ofReal_injective ((hW3 i).symm.trans (diag W i))
  · rintro ⟨U, hU1, hU2, hU3⟩
    refine ⟨B * U, ?_, ?_, fun i => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul,
        hU1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul]
    · rw [diag, hU3 i]
