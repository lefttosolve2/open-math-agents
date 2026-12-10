import OMAStatements.S_mo_182256

namespace OMA.Helpers

open Matrix OMA.S_mo_182256

theorem mo182256_rowmul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (M * N).row i = N.vecMulLinear (M.row i) := by
  ext j
  simp [Matrix.row, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem mo182256_image {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M := by
  unfold rowSimplex
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  congr 3

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  refine ⟨OMA.Helpers.mo182256_image M N, ?_, ?_⟩
  · intro u v
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_transpose]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨?_, fun i => ?_⟩
    · rw [← OMA.Helpers.mo182256_image, Matrix.mul_nonsing_inv M hu]
    · rw [← OMA.Helpers.mo182256_rowmul, Matrix.nonsing_inv_mul M hu]
