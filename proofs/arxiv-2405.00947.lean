import OMAStatements.S_arxiv_2405_00947
import Mathlib

open scoped InnerProductSpace Matrix

theorem OMA.quad_grad {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : F →L[ℝ] G) (M : G →L[ℝ] G) (hsymm : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ)
    (c : G) (x₀ : F) (g : F) (hadj : ∀ h, ⟪M (c + T x₀), T h⟫_ℝ = ⟪g, h⟫_ℝ) :
    HasGradientAt (fun x => ⟪c + T x, M (c + T x)⟫_ℝ) ((2 : ℝ) • g) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hb : HasFDerivAt (fun x => c + T x) T x₀ := T.hasFDerivAt.const_add c
  have hMb : HasFDerivAt (fun x => M (c + T x)) (M.comp T) x₀ := M.hasFDerivAt.comp x₀ hb
  have h := HasFDerivAt.inner ℝ hb hMb
  refine h.congr_fderiv ?_
  ext y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  rw [← hadj y, ← hsymm, real_inner_comm (T y)]
  ring

theorem OMA.mat_adj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  have h1 : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, LinearMap.adjoint_inner_left]

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have hLT : Lᵀ = L := by
    have := hL.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  constructor
  · have key := OMA.quad_grad (LinearMap.toContinuousLinearMap B₂.toEuclideanLin)
      (LinearMap.toContinuousLinearMap L.toEuclideanLin) ?_ B₁ 0
      (B₂ᵀ.toEuclideanLin (L.toEuclideanLin B₁)) ?_
    · exact key
    · intro x y
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [OMA.mat_adj L x y, hLT]
    · intro h
      simp only [LinearMap.coe_toContinuousLinearMap', map_zero, add_zero]
      rw [OMA.mat_adj B₂]
  · have key := OMA.quad_grad (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (LinearMap.toContinuousLinearMap (Matrix.diagonal β).toEuclideanLin) ?_ (-demand) current
      ((Matrix.diagonal β).toEuclideanLin (current - demand)) ?_
    · have hfun : OMA.S_arxiv_2405_00947.incentiveObjective β demand =
          fun x => ⟪-demand + (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x,
            (LinearMap.toContinuousLinearMap (Matrix.diagonal β).toEuclideanLin)
              (-demand + (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x)⟫_ℝ := by
        funext x
        simp only [OMA.S_arxiv_2405_00947.incentiveObjective, ContinuousLinearMap.id_apply,
          LinearMap.coe_toContinuousLinearMap', sub_eq_neg_add]
      rw [hfun]
      exact key
    · intro x y
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [OMA.mat_adj (Matrix.diagonal β) x y, Matrix.diagonal_transpose]
    · intro h
      simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.id_apply,
        sub_eq_neg_add]
