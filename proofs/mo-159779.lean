import OMAStatements.S_mo_159779
import Mathlib

/-!
# Proof for MathOverflow 159779

Proves `OMA.S_mo_159779.main`:
1. Block congruence with unitriangular matrices `P = fromBlocks 1 1 0 1` and
   `Q = fromBlocks 1 (-1) 0 1` transforms `charmatrix (fromBlocks A B B A)` into the block
   lower-triangular matrix `fromBlocks ((A + B).charmatrix) 0 (-(B.map C)) ((A - B).charmatrix)`,
   giving `(fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly`.
2. Root equivalence follows immediately since `ℂ` is an integral domain.
-/

namespace OMA.P_mo_159779

private theorem proof_main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly ∧
    ∀ μ : ℂ, (Matrix.fromBlocks A B B A).charpoly.IsRoot μ ↔
      (A + B).charpoly.IsRoot μ ∨ (A - B).charpoly.IsRoot μ := by
  intro n A B
  have hchar : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Polynomial ℂ) :=
      Matrix.fromBlocks 1 1 0 1
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Polynomial ℂ) :=
      Matrix.fromBlocks 1 (-1) 0 1
    let U : Matrix (Fin n) (Fin n) (Polynomial ℂ) := A.charmatrix
    let V : Matrix (Fin n) (Fin n) (Polynomial ℂ) := -(B.map Polynomial.C)
    have hK : (Matrix.fromBlocks A B B A).charmatrix = Matrix.fromBlocks U V V U := by
      ext i j : 2
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.charmatrix, U, V, Matrix.scalar_apply, Matrix.diagonal_apply]
    have hUV_add : U + V = (A + B).charmatrix := by
      refine Matrix.ext fun i j => ?_
      simp only [U, V, Matrix.charmatrix, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.scalar_apply, map_add]
      ring
    have hUV_sub : U - V = (A - B).charmatrix := by
      refine Matrix.ext fun i j => ?_
      simp only [U, V, Matrix.charmatrix, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.scalar_apply, map_sub]
      ring
    have hmul : P * Matrix.fromBlocks U V V U * Q = Matrix.fromBlocks (U + V) 0 V (U - V) := by
      dsimp [P, Q]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.mul_neg, add_zero, zero_add]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp <;> abel
    have hP : P.det = 1 := by
      dsimp [P]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have hQ : Q.det = 1 := by
      dsimp [Q]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, hP, hQ, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂, hUV_add, hUV_sub] at hdet
    change (Matrix.fromBlocks A B B A).charmatrix.det = (A + B).charmatrix.det * (A - B).charmatrix.det
    rw [hK, hdet]
  refine ⟨hchar, fun μ => ?_⟩
  rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  rfl

end OMA.P_mo_159779

/-- Proves `OMA.S_mo_159779.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_159779.main :=
  OMA.P_mo_159779.proof_main
