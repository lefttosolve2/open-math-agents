import OMAStatements.S_mo_62719

namespace OMA.Helpers

open Matrix

theorem mo62719_swap {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (v w : Fin m → ℝ) :
    (J *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Jᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem mo62719_identity {m : ℕ} (g J : Matrix (Fin m) (Fin m) ℝ) (hJ : Jᵀ = -J) (c : ℝ)
    (v : Fin m → ℝ) :
    ((1 + c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((1 + c • J) *ᵥ v)) - ((c • J) *ᵥ v) ⬝ᵥ (g *ᵥ ((c • J) *ᵥ v)) =
      v ⬝ᵥ ((g + c • (g * J - J * g)) *ᵥ v) := by
  have h1 : (1 + c • J) *ᵥ v = v + c • (J *ᵥ v) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]
  have h2 : (c • J) *ᵥ v = c • (J *ᵥ v) := smul_mulVec c J v
  rw [h1, h2]
  have h3 : (J *ᵥ v) ⬝ᵥ (g *ᵥ v) = - (v ⬝ᵥ ((J * g) *ᵥ v)) := by
    rw [mo62719_swap, hJ, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [h3, add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  ring

end OMA.Helpers

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ hJJ c
  set M := g + c • (g * J - J * g) with hM
  have hgH : gᵀ = g := by
    have := hg.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hMH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_mul, hgH, hJ, Matrix.neg_mul, Matrix.mul_neg]
    abel
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpos⟩ v hv
    have := hpos hv
    rw [star_trivial] at this
    have e := OMA.Helpers.mo62719_identity g J hJ c v
    linarith
  · intro h
    refine ⟨hMH, fun v hv => ?_⟩
    rw [star_trivial, ← OMA.Helpers.mo62719_identity g J hJ c v]
    linarith [h v hv]
