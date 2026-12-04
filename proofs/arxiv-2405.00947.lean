import OMAStatements.S_arxiv_2405_00947
import Mathlib

/-!
Both claims are instances of one fact: for a symmetric matrix S, the map
eps |-> <v0 + C eps, S (v0 + C eps)> has gradient 2 C^T S (v0 + C eps0) at eps0.
The derivative comes from `HasFDerivAt.inner`, and it is identified with the
gradient by moving the matrices across the inner product via the adjoint.
-/

open scoped InnerProductSpace Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have T : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin p))
      (y : EuclideanSpace ℝ (Fin q)),
      ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪Mᵀ.toEuclideanLin x, y⟫_ℝ := by
    intro p q M x y
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have G : ∀ (p q : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
      (v₀ : EuclideanSpace ℝ (Fin p)) (ε₀ : EuclideanSpace ℝ (Fin q)), Sᵀ = S →
      HasGradientAt (fun ε => ⟪v₀ + C.toEuclideanLin ε,
        S.toEuclideanLin (v₀ + C.toEuclideanLin ε)⟫_ℝ)
        ((2 : ℝ) • Cᵀ.toEuclideanLin (S.toEuclideanLin (v₀ + C.toEuclideanLin ε₀))) ε₀ := by
    intro p q S C v₀ ε₀ hS
    have hu : HasFDerivAt (fun ε => v₀ + LinearMap.toContinuousLinearMap C.toEuclideanLin ε)
        (LinearMap.toContinuousLinearMap C.toEuclideanLin) ε₀ :=
      (LinearMap.toContinuousLinearMap C.toEuclideanLin).hasFDerivAt.const_add v₀
    have hw := (LinearMap.toContinuousLinearMap S.toEuclideanLin).hasFDerivAt.comp ε₀ hu
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hu.inner ℝ hw).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      LinearMap.coe_toContinuousLinearMap', Function.comp_apply]
    rw [T p p S (v₀ + C.toEuclideanLin ε₀) (C.toEuclideanLin h), hS,
      real_inner_comm (S.toEuclideanLin (v₀ + C.toEuclideanLin ε₀)) (C.toEuclideanLin h),
      T p q C (S.toEuclideanLin (v₀ + C.toEuclideanLin ε₀)) h, real_inner_smul_left]
    ring
  have hLt : Lᵀ = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hL.isHermitian
  have hone : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
    intro x
    show WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) = x
    rw [Matrix.one_mulVec]
  constructor
  · have h1 := G m n L B₂ B₁ 0 hLt
    simp only [map_zero, add_zero] at h1
    exact h1
  · have h2 := G n n (Matrix.diagonal β) 1 (-demand) current (Matrix.diagonal_transpose β)
    simp only [hone, Matrix.transpose_one, neg_add_eq_sub] at h2
    exact h2
