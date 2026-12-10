import OMAStatements.S_mo_182256

open scoped BigOperators
open Matrix Set

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have hrow_mul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d),
      B.vecMulLinear (A.row i) = (A * B).row i := by
    intro A B i
    ext j
    simp [Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row]
  have hsimplex : ∀ (A B : Matrix (Fin d) (Fin d) ℝ),
      OMA.S_mo_182256.rowSimplex (A * B) = B.vecMulLinear '' OMA.S_mo_182256.rowSimplex A := by
    intro A B
    unfold OMA.S_mo_182256.rowSimplex
    rw [LinearMap.image_convexHull]
    congr 1
    ext v
    simp only [mem_image, mem_insert_iff, mem_range]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · exact ⟨A.row i, Or.inr ⟨i, rfl⟩, hrow_mul A B i⟩
    · rintro ⟨u, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl (map_zero _)
      · exact Or.inr ⟨i, (hrow_mul A B i).symm⟩
  refine ⟨hsimplex M N, ?_, ?_⟩
  · intro u v
    simp only [Matrix.vecMulLinear_apply, dotProduct, Matrix.vecMul, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro hdet
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    have hmul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    constructor
    · rw [← hsimplex M M⁻¹, hmul]
    · intro i
      rw [hrow_mul M⁻¹ M i, hmul']
