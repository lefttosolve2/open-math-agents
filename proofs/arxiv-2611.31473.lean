import OMAStatements.S_arxiv_2611_31473

-- Problem: arxiv-2611.31473
-- Right-multiply by the unipotent block matrix [[1,0],[v^T,1]] (det 1) to add u v^T to X; the second identity is rank_transpose.

open OMA.S_arxiv_2611_31473
open scoped Matrix

theorem mainProof : ∀ (K m n : Type) [Field K] [Fintype m] [Fintype n]
    (X : Matrix m n K) (u : m → K) (v : n → K),
    (Matrix.fromCols (X + Matrix.vecMulVec u v) (column u)).rank =
      (Matrix.fromCols X (column u)).rank ∧
    (Matrix.fromCols X (column u)).rank =
      (Matrix.fromRows Xᵀ (column u)ᵀ).rank := by
  intro K m n _ _ _ X u v
  classical
  let r : Matrix (Fin 1) n K := Matrix.of fun _ j => v j
  let E : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) K := Matrix.fromBlocks 1 0 r 1
  let A : Matrix m (n ⊕ Fin 1) K := Matrix.fromCols X (column u)
  have hE : A * E = Matrix.fromCols (X + Matrix.vecMulVec u v) (column u) := by
    simp only [A, E]
    rw [Matrix.fromCols_mul_fromBlocks]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_one]
      rw [Matrix.mul_apply]
      simp [column, r, Matrix.vecMulVec_apply]
    · simp
  have hdet : IsUnit E.det := by
    simp only [E]; rw [Matrix.det_fromBlocks_zero₁₂]; simp
  constructor
  · rw [← hE, Matrix.rank_mul_eq_left_of_isUnit_det E A hdet]
  · rw [← Matrix.rank_transpose, Matrix.transpose_fromCols]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31473.main := mainProof
