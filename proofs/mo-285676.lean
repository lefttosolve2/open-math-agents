import OMAStatements.S_mo_285676
import Mathlib

/-!
Proof of mo-285676. By the chain rule the derivative of `y ↦ ρ(g) f(q⁻¹ y)` at `x` in direction
`e_j` is `ρ(g) Df(q⁻¹x)(q⁻¹ e_j)`. The hypothesis with `v = q⁻¹ e_j` gives
`ι(e_j) g = g ι(q⁻¹ e_j)`, so the Dirac sum becomes `ρ(g) ∑_j ρ(ι(u_j)) Df(q⁻¹x)(u_j)` with the
orthonormal basis `u_j = q⁻¹ e_j`. Finally `∑_j B(u_j, u_j)` does not depend on the orthonormal
basis for the bilinear `B(u, v) = ρ(ι u)(L v)`: expand `u_j` in the standard basis and then use
`∑_j ⟪u_j, e_i⟫ u_j = e_i`.
Credit: @yhay81
-/

open OMA.S_mo_285676
open scoped InnerProductSpace

private theorem basis_indep {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] F) (b : OrthonormalBasis (Fin n) ℝ (Base n)) :
    ∑ j, B (b j) (b j) = ∑ i, B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : ∀ j, B (b j) (b j) = ∑ i, ⟪e i, b j⟫_ℝ • B (b j) (e i) := by
    intro j
    rw [congrArg (B (b j)) (e.sum_repr' (b j)).symm, map_sum]
    simp only [map_smul]
  have h2 : ∀ i, B (e i) (e i) = ∑ j, ⟪b j, e i⟫_ℝ • B (b j) (e i) := by
    intro i
    rw [congrArg (fun u => B u (e i)) (b.sum_repr' (e i)).symm]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm]

theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q hq f hf x
  set G : Module.End ℂ (Spinors n) := ρ (g : CliffordAlgebra _)
  let M : Spinors n →L[ℝ] Spinors n := LinearMap.toContinuousLinearMap (G.restrictScalars ℝ)
  have hdf : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((hf.differentiable (by simp)) y).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (f (q.symm y)))
      (M.comp ((fderiv ℝ f (q.symm x)).comp
        (q.symm.toContinuousLinearEquiv : Base n →L[ℝ] Base n))) x := by
    have h1 : HasFDerivAt (fun y => q.symm y)
        (q.symm.toContinuousLinearEquiv : Base n →L[ℝ] Base n) x :=
      q.symm.toContinuousLinearEquiv.hasFDerivAt
    have h2 := (hdf (q.symm x)).comp x h1
    exact M.hasFDerivAt.comp x h2
  unfold dirac
  rw [hcomp.fderiv]
  set L := fderiv ℝ f (q.symm x)
  -- rewrite each term using the hypothesis
  have hterm : ∀ j : Fin n,
      ρ (CliffordAlgebra.ι (euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j))
        ((M.comp (L.comp (q.symm.toContinuousLinearEquiv : Base n →L[ℝ] Base n)))
          (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      G (ρ (CliffordAlgebra.ι (euclideanQuadratic n) (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))
        (L (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))) := by
    intro j
    have hh := hq (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
    rw [LinearIsometryEquiv.apply_symm_apply] at hh
    have := congrArg (fun c => ρ c (L (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))) hh
    simp only [map_mul, Module.End.mul_apply] at this
    simpa [M, G] using this
  simp_rw [hterm]
  rw [← map_sum]
  congr 1
  let B : Base n →ₗ[ℝ] Base n →ₗ[ℝ] Spinors n :=
    LinearMap.mk₂ ℝ (fun u v => ρ (CliffordAlgebra.ι (euclideanQuadratic n) u) (L v))
      (fun u u' v => by simp [map_add])
      (fun c u v => by
        rw [map_smul, map_smul]
        rfl)
      (fun u v v' => by simp [map_add])
      (fun c u v => by
        rw [map_smul]
        exact LinearMap.map_smul_of_tower _ c _)
  have := basis_indep B ((EuclideanSpace.basisFun (Fin n) ℝ).map q.symm)
  simpa [B, OrthonormalBasis.map_apply] using this
