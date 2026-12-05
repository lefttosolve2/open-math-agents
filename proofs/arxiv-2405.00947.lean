import OMAStatements.S_arxiv_2405_00947

namespace OMA.P_arxiv_2405_00947

open OMA.S_arxiv_2405_00947
open scoped InnerProductSpace Matrix

private lemma toEuclideanLin_inner_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Vec m) (v : Vec n) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma symm_quad_hasGradientAt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : Aᵀ = A) (b x₀ : Vec k) :
    HasGradientAt (fun x => ⟪x - b, A.toEuclideanLin (x - b)⟫_ℝ)
      ((2 : ℝ) • A.toEuclideanLin (x₀ - b)) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : Vec k →L[ℝ] Vec k := A.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt (fun x : Vec k => x - b) (ContinuousLinearMap.id ℝ (Vec k)) x₀ :=
    (hasFDerivAt_id x₀).sub_const b
  have h2 : HasFDerivAt (fun x : Vec k => A.toEuclideanLin (x - b)) L x₀ := by
    simpa [L, Function.comp_def] using (L.hasFDerivAt (x := x₀ - b)).comp x₀ h1
  have hinner := h1.inner ℝ h2
  refine hinner.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, L, LinearMap.coe_toContinuousLinearMap']
  have hsym : ⟪x₀ - b, A.toEuclideanLin h⟫_ℝ = ⟪A.toEuclideanLin (x₀ - b), h⟫_ℝ := by
    rw [toEuclideanLin_inner_transpose, hA]
  rw [hsym, real_inner_comm h (A.toEuclideanLin (x₀ - b))]
  ring

theorem solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have hLT : Lᵀ = L := by
    have hh := hL.isHermitian
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hh i) j
  constructor
  · rw [hasGradientAt_iff_hasFDerivAt]
    let B2C : Vec n →L[ℝ] Vec m := B₂.toEuclideanLin.toContinuousLinearMap
    let LC : Vec m →L[ℝ] Vec m := L.toEuclideanLin.toContinuousLinearMap
    have hb : HasFDerivAt (fun ε : Vec n => B₁ + B₂.toEuclideanLin ε) B2C 0 := by
      have h0 := (B2C.hasFDerivAt (x := (0 : Vec n))).const_add B₁
      exact h0
    have hLb : HasFDerivAt (fun ε : Vec n => L.toEuclideanLin (B₁ + B₂.toEuclideanLin ε))
        (LC.comp B2C) 0 := by
      have h0 := (LC.hasFDerivAt (x := B₁ + B₂.toEuclideanLin 0)).comp 0 hb
      exact h0
    have hinner := hb.inner ℝ hLb
    refine hinner.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real,
      B2C, LC, LinearMap.coe_toContinuousLinearMap', map_zero, add_zero]
    have hsym : ⟪B₁, L.toEuclideanLin (B₂.toEuclideanLin h)⟫_ℝ =
        ⟪L.toEuclideanLin B₁, B₂.toEuclideanLin h⟫_ℝ := by
      rw [toEuclideanLin_inner_transpose, hLT]
    rw [hsym, real_inner_comm (L.toEuclideanLin B₁) (B₂.toEuclideanLin h),
      toEuclideanLin_inner_transpose B₂ (L.toEuclideanLin B₁) h]
    ring
  · have hdiag : (Matrix.diagonal β)ᵀ = Matrix.diagonal β := Matrix.diagonal_transpose β
    exact symm_quad_hasGradientAt (Matrix.diagonal β) hdiag demand current

end OMA.P_arxiv_2405_00947

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main :=
  OMA.P_arxiv_2405_00947.solution
