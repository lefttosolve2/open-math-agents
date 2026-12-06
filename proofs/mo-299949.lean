import OMAStatements.S_mo_299949
import Mathlib

/-!
# Proof for mo-299949: Diagonal elements of Hermitian matrices with given eigenvalues

Given an orthonormal frame `B : Matrix (Fin n) (Fin r) ℂ` (`B.conjTranspose * B = 1`), another
orthonormal frame `W` satisfies `W * W.conjTranspose = B * B.conjTranspose` iff `W = B * U` for
a unitary `U : Matrix (Fin r) (Fin r) ℂ` (explicitly `U = B.conjTranspose * W` in the forward
direction and `W = B * U` in the backward direction).
-/

private lemma mul_real_mul_star (z : ℂ) (a : ℝ) :
    z * (a : ℂ) * star z = ((a * Complex.normSq z : ℝ) : ℂ) := by
  have hs : star z = starRingEnd ℂ z := rfl
  rw [hs]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

private lemma diag_mul_diagonal_conjTranspose {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ)
    (lam : Fin r → ℝ) (i : Fin n) :
    (W * Matrix.diagonal (fun j => (lam j : ℂ)) * W.conjTranspose) i i =
      ((∑ j : Fin r, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => mul_real_mul_star (W i k) (lam k)

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW1, hW2, hWd⟩
    refine ⟨B.conjTranspose * W, ?_, ?_, ?_⟩
    · calc
        (B.conjTranspose * W).conjTranspose * (B.conjTranspose * W) =
            W.conjTranspose * (B * B.conjTranspose) * W := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = W.conjTranspose * (W * W.conjTranspose) * W := by rw [hW2]
        _ = (W.conjTranspose * W) * (W.conjTranspose * W) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hW1, Matrix.mul_one]
    · calc
        (B.conjTranspose * W) * (B.conjTranspose * W).conjTranspose =
            B.conjTranspose * (W * W.conjTranspose) * B := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = B.conjTranspose * (B * B.conjTranspose) * B := by rw [hW2]
        _ = (B.conjTranspose * B) * (B.conjTranspose * B) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hB, Matrix.mul_one]
    · intro i
      have hBU : B * (B.conjTranspose * W) = W := by
        calc
          B * (B.conjTranspose * W) = (B * B.conjTranspose) * W := by rw [Matrix.mul_assoc]
          _ = (W * W.conjTranspose) * W := by rw [hW2]
          _ = W * (W.conjTranspose * W) := by rw [Matrix.mul_assoc]
          _ = W := by rw [hW1, Matrix.mul_one]
      rw [hBU]
      apply Complex.ofReal_injective
      rw [← diag_mul_diagonal_conjTranspose W lam i, hWd i]
  · rintro ⟨U, hU1, hU2, hUd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · calc
        (B * U).conjTranspose * (B * U) = U.conjTranspose * (B.conjTranspose * B) * U := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U.conjTranspose * U := by rw [hB, Matrix.mul_one]
        _ = 1 := hU1
    · calc
        (B * U) * (B * U).conjTranspose = B * (U * U.conjTranspose) * B.conjTranspose := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = B * B.conjTranspose := by rw [hU2, Matrix.mul_one]
    · intro i
      rw [diag_mul_diagonal_conjTranspose (B * U) lam i, ← hUd i]
