import OMAStatements.S_mo_486692

namespace OMA.S_mo_486692

open scoped TensorProduct
open WithConv

variable {k R D : Type} [Field k] [CommRing R] [CommRing D]
  [HopfAlgebra k R] [HopfAlgebra k D]

private theorem dual_separates (B : Type) [CommRing B] [Algebra k B]
    {x y : B ⊗[k] D} (h : ∀ φ : Module.Dual B (B ⊗[k] D), φ x = φ y) : x = y :=
  (Module.Basis.eval_injective ((Module.Free.chooseBasis k D).baseChange B))
    (LinearMap.ext h)

/-- The group law on the formal group dualizes to multiplication of distributions. -/
private noncomputable def pushBialg (act : LeftAction k R D)
    (B : Type) [CommRing B] [Algebra k B] (g : Point k R B) :
    B ⊗[k] D →ₐc[B] B ⊗[k] D where
  toCoalgHom := act.push B g
  map_one' := dual_separates B (act.counit_pullback B g)
  map_mul' x y := dual_separates B (fun φ => act.comul_pullback B g φ x y)

private noncomputable def transpose (act : LeftAction k R D) : D →ₐ[k] D ⊗[k] R :=
  let f : R ⊗[k] D →ₐ[R] R ⊗[k] D := pushBialg act R (toConv (AlgHom.id k R))
  (Algebra.TensorProduct.comm k R D).toAlgHom.comp
    ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight)

private theorem pairing_eval (φ : Module.Dual k D) (h : Module.Dual k R) (x : R ⊗[k] D) :
    h ((((Algebra.ofId k R).toLinearMap.comp φ).liftBaseChange R) x) =
      TensorProduct.dualDistrib k D R (φ ⊗ₜ[k] h) (Algebra.TensorProduct.comm k R D x) := by
  induction x with
  | zero => simp
  | tmul r d =>
      rw [LinearMap.liftBaseChange_tmul, Algebra.TensorProduct.comm_tmul,
        TensorProduct.dualDistrib_apply]
      change h (r * algebraMap k R (φ d)) = φ d * h r
      rw [mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add x y hx hy => simp [hx, hy]

private theorem tensor_pairing_separates {x y : D ⊗[k] R}
    (heq : ∀ (φ : Module.Dual k D) (h : Module.Dual k R),
      TensorProduct.dualDistrib k D R (φ ⊗ₜ[k] h) x =
        TensorProduct.dualDistrib k D R (φ ⊗ₜ[k] h) y) : x = y := by
  let b := Module.Free.chooseBasis k D
  apply (Algebra.TensorProduct.comm k D R).injective
  apply (b.baseChange R).ext_elem
  intro i
  let φ := b.coord i
  have hcoord : (b.baseChange R).coord i =
      ((Algebra.ofId k R).toLinearMap.comp φ).liftBaseChange R := by
    apply (LinearMap.liftBaseChangeEquiv R).symm.injective
    apply LinearMap.ext
    intro d
    simp [φ, Module.Basis.baseChange_repr_tmul, Module.Basis.coord_apply, Algebra.smul_def]
  change (b.baseChange R).coord i (Algebra.TensorProduct.comm k D R x) =
    (b.baseChange R).coord i (Algebra.TensorProduct.comm k D R y)
  rw [hcoord]
  apply Module.Basis.eval_injective (Module.Free.chooseBasis k R)
  apply LinearMap.ext
  intro h
  simp only [Module.Dual.eval_apply]
  rw [pairing_eval, pairing_eval,
    show Algebra.TensorProduct.comm k R D = (Algebra.TensorProduct.comm k D R).symm from rfl,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  exact heq φ h

private theorem specialize_transpose (act : LeftAction k R D)
    {B : Type} [CommRing B] [Algebra k B] (g : Point k R B) :
    specialize (transpose act) g = (pushBialg act B g : B ⊗[k] D →ₐ[B] B ⊗[k] D) := by
  apply (AlgHom.liftEquiv k B D (B ⊗[k] D)).symm.injective
  apply AlgHom.ext
  intro d
  simp only [specialize, Equiv.symm_apply_apply, AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply]
  change Algebra.TensorProduct.map g.ofConv (AlgHom.id k D)
      (Algebra.TensorProduct.comm k D R
        (Algebra.TensorProduct.comm k R D (act.push R (toConv (AlgHom.id k R)) (1 ⊗ₜ[k] d)))) =
    act.push B g (1 ⊗ₜ[k] d)
  rw [show Algebra.TensorProduct.comm k D R = (Algebra.TensorProduct.comm k R D).symm from rfl,
    AlgEquiv.symm_apply_apply]
  simpa using act.natural g.ofConv (toConv (AlgHom.id k R)) (1 ⊗ₜ[k] d)

private theorem complete {k R D : Type} [Field k] [CommRing R] [CommRing D]
    [HopfAlgebra k R] [HopfAlgebra k D] [Module.Finite k R] [Coalgebra.IsCocomm k D]
    (act : LeftAction k R D) :
    ∃ δ : D →ₐ[k] D ⊗[k] R,
      IsTranspose act δ ∧
      (∀ δ' : D →ₐ[k] D ⊗[k] R, IsTranspose act δ' → δ' = δ) ∧
      ∀ (B : Type) [CommRing B] [Algebra k B] (χ ψ : Character k D B) (g h : Point k R B),
        (∀ x : B ⊗[k] D, rightAct δ χ g x = χ (act.push B g x)) ∧
        rightAct δ χ 1 = χ ∧
        rightAct δ (rightAct δ χ g) h = rightAct δ χ (g * h) ∧
        rightAct δ (1 : Character k D B) g = 1 ∧
        rightAct δ (χ * ψ) g = rightAct δ χ g * rightAct δ ψ g := by
  have htranspose : IsTranspose act (transpose act) := by
    intro φ h d
    exact pairing_eval φ h (act.push R (toConv (AlgHom.id k R)) (1 ⊗ₜ[k] d))
  refine ⟨transpose act, htranspose, ?_, ?_⟩
  · intro δ' hδ'
    apply AlgHom.ext
    intro d
    exact tensor_pairing_separates (fun φ h => (hδ' φ h d).symm.trans (htranspose φ h d))
  · intro B _ _ χ ψ g h
    simp only [rightAct, specialize_transpose, ofConv_toConv]
    refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · apply ofConv_injective
      apply AlgHom.ext
      intro x
      exact congrArg χ.ofConv (act.one_apply B x)
    · apply ofConv_injective
      apply AlgHom.ext
      intro x
      exact congrArg χ.ofConv (act.mul_apply B g h x).symm
    · apply ofConv_injective
      simp only [ofConv_toConv, AlgHom.convOne_def, AlgHom.comp_assoc, BialgHom.counitAlgHom_comp]
    · exact congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib χ ψ (pushBialg act B g))

end OMA.S_mo_486692

theorem OMA.solution : type_of% @OMA.S_mo_486692.main :=
  @OMA.S_mo_486692.complete
