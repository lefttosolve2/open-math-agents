import OMAStatements.S_mo_386638
import Mathlib
open OMA.S_mo_386638
open scoped TensorProduct
private theorem evchange {n} (a : V n ≃ₗ[ℝ] V n) (x : V n) (p : P n) : MvPolynomial.eval x (change a p) = MvPolynomial.eval (a.symm x) p := by
  have hx : (∑ j : Fin n, x j • Pi.single j (1 : ℝ)) = x := by ext i; simp [Pi.single_apply]
  have h : (MvPolynomial.aeval x).comp (change a) = MvPolynomial.aeval (a.symm x) := by
    ext i
    simp only [change, AlgHom.comp_apply]
    simp [MvPolynomial.aeval_def, mul_comm]
    simpa [map_sum, Finset.sum_apply] using congrArg (fun z => a.symm z i) hx
  exact DFunLike.congr_fun h p

theorem OMA.solution : type_of% @OMA.S_mo_386638.main := by
  classical
  intro n G W _ _ _ A B
  let E : (P n ⊗[ℝ] W) →ₗ[ℝ] (V n → W) := LinearMap.pi fun x => (TensorProduct.lid ℝ W).toLinearMap.comp ((MvPolynomial.aeval x : P n →ₐ[ℝ] ℝ).toLinearMap.rTensor W)
  have pure (p : P n) (w : W) (x : V n) : E (p ⊗ₜ[ℝ] w) x = MvPolynomial.eval x p • w := rfl
  let b := Module.Free.chooseBasis ℝ W
  let D := (TensorProduct.congr (LinearEquiv.refl ℝ (P n)) b.repr).trans (TensorProduct.finsuppScalarRight ℝ ℝ (P n) _)
  have coord (t : P n ⊗[ℝ] W) (i) (x : V n) : MvPolynomial.eval x (D t i) = b.repr (E t x) i := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | tmul p w =>
      simp only [D, TensorProduct.finsuppScalarRight_apply_tmul, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, Finsupp.sum_apply, pure]
      rw [Finsupp.sum]
      simp only [Finsupp.single_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [Algebra.smul_def, mul_comm]
      · intro j _ hj; simp [hj]
      · intro hi; simp [Finsupp.notMem_support_iff.mp hi]
  have inj : Function.Injective E := by
    intro u v h
    apply D.injective
    ext i : 1
    apply MvPolynomial.funext
    intro x
    rw [coord, coord, h]
  refine ⟨E, inj, pure, le_antisymm ?_ ?_, ?_⟩
  · rintro f ⟨t,rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p w => exact Submodule.subset_span ⟨p,w,rfl⟩
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  · apply Submodule.span_le.mpr
    rintro f ⟨p,w,rfl⟩
    exact ⟨p ⊗ₜ[ℝ] w,rfl⟩
  intro t
  have inter (g : G) (x : V n) : E (TensorProduct.map (change (A g)).toLinearMap (B g).toLinearMap t) (A g x) = B g (E t x) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [hu,hv]
    | tmul p w => simp [pure, evchange]
  constructor
  · intro h g x
    simpa [h g] using inter g x
  · intro h g
    apply inj
    funext y
    obtain ⟨x,rfl⟩ := (A g).surjective y
    rw [inter, h]
