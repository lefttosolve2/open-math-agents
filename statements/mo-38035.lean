import Mathlib

/-!
# A question about the smash product

Source: https://mathoverflow.net/questions/38035
Credit: @pankajarm

What is stated:
Let `K` be an algebraically closed field, `H` a finite-dimensional semisimple and
cosemisimple Hopf `K`-algebra (cosemisimplicity expressed as semisimplicity of the
convolution dual algebra `H* = DualHopf K H`), and `A` a finite-dimensional left
`H`-module algebra. Then `A`, embedded in the iterated smash product `A # H # H*`
(`DoubleSmash K H A`) via `a ↦ (a ⊗ 1) ⊗ ε`, is a direct summand of `A # H # H*`
as an `A`-bimodule: there exists an `A`-sub-bimodule `N` complementary to the
range of `embedA`.
-/

namespace OMA.S_mo_38035

open scoped TensorProduct

abbrev DualHopf (K H : Type*) [Field K] [Ring H] [HopfAlgebra K H] :=
  WithConv (H →ₗ[K] K)

noncomputable def dualComul {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] :
    DualHopf K H →ₗ[K] DualHopf K H ⊗[K] DualHopf K H :=
  let e : (H →ₗ[K] K) ≃ₗ[K] DualHopf K H := (WithConv.linearEquiv K (H →ₗ[K] K)).symm
  let pull : DualHopf K H →ₗ[K] Module.Dual K (H ⊗[K] H) :=
    { toFun := fun f => f.ofConv.comp (LinearMap.mul' K H)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
  (TensorProduct.map e.toLinearMap e.toLinearMap).comp
    ((TensorProduct.dualDistribEquiv K H H).symm.toLinearMap.comp pull)

class HModuleAlgebra (K H A : Type*) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] where
  act : H →ₗ[K] A →ₗ[K] A
  act_one_left : ∀ a, act 1 a = a
  act_mul_left : ∀ h k a, act (h * k) a = act h (act k a)
  act_one_right : ∀ h, act h 1 = Coalgebra.counit (R := K) h • (1 : A)
  act_mul_right : ∀ h a b,
    act h (a * b) =
      LinearMap.mul' K A ((TensorProduct.map (act.flip a) (act.flip b))
        (Coalgebra.comul (R := K) h))

noncomputable def smashStep {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A] (a b : A) (k : H) :
    (H ⊗[K] H) →ₗ[K] (A ⊗[K] H) :=
  TensorProduct.lift <|
    LinearMap.mk₂ K
      (fun h₁ h₂ => (a * HModuleAlgebra.act (K := K) h₁ b) ⊗ₜ[K] (h₂ * k))
      (fun _ _ _ => by simp [mul_add, TensorProduct.add_tmul])
      (fun _ _ _ => by simp [TensorProduct.smul_tmul'])
      (fun _ _ _ => by simp [add_mul, TensorProduct.tmul_add])
      (fun _ _ _ => by simp [TensorProduct.tmul_smul])

noncomputable def smashMul {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A] :
    (A ⊗[K] H) →ₗ[K] (A ⊗[K] H) →ₗ[K] (A ⊗[K] H) :=
  have hst : ∀ (a b : A) (k h₁ h₂ : H),
      smashStep (K := K) a b k (h₁ ⊗ₜ[K] h₂) =
        (a * HModuleAlgebra.act (K := K) h₁ b) ⊗ₜ[K] (h₂ * k) := fun _ _ _ _ _ => rfl
  TensorProduct.lift <|
    LinearMap.mk₂ K
      (fun a h =>
        TensorProduct.lift <|
          LinearMap.mk₂ K
            (fun b k => smashStep (K := K) a b k (Coalgebra.comul (R := K) h))
            (fun b₁ b₂ k => by
              induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
              | zero => simp
              | tmul h₁ h₂ => simp [hst, mul_add, TensorProduct.add_tmul]
              | add x y hx hy => simp [hx, hy]; abel)
            (fun c b k => by
              induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
              | zero => simp
              | tmul h₁ h₂ => simp [hst, TensorProduct.smul_tmul']
              | add x y hx hy => simp [hx, hy, smul_add])
            (fun b k₁ k₂ => by
              induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
              | zero => simp
              | tmul h₁ h₂ => simp [hst, mul_add, TensorProduct.tmul_add]
              | add x y hx hy => simp [hx, hy]; abel)
            (fun c b k => by
              induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
              | zero => simp
              | tmul h₁ h₂ => simp [hst, TensorProduct.tmul_smul]
              | add x y hx hy => simp [hx, hy, smul_add]))
      (fun a₁ a₂ h => by
        apply TensorProduct.ext'
        intro b k
        change smashStep (K := K) (a₁ + a₂) b k (Coalgebra.comul (R := K) h) =
          smashStep (K := K) a₁ b k (Coalgebra.comul (R := K) h) +
          smashStep (K := K) a₂ b k (Coalgebra.comul (R := K) h)
        induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
        | zero => simp
        | tmul h₁ h₂ => simp [hst, add_mul, TensorProduct.add_tmul]
        | add x y hx hy => simp [hx, hy]; abel)
      (fun c a h => by
        apply TensorProduct.ext'
        intro b k
        change smashStep (K := K) (c • a) b k (Coalgebra.comul (R := K) h) =
          c • smashStep (K := K) a b k (Coalgebra.comul (R := K) h)
        induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
        | zero => simp
        | tmul h₁ h₂ => simp [hst, TensorProduct.smul_tmul']
        | add x y hx hy => simp [hx, hy, smul_add])
      (fun a h₁ h₂ => by
        apply TensorProduct.ext'
        intro b k
        change smashStep (K := K) a b k (Coalgebra.comul (R := K) (h₁ + h₂)) =
          smashStep (K := K) a b k (Coalgebra.comul (R := K) h₁) +
          smashStep (K := K) a b k (Coalgebra.comul (R := K) h₂)
        simp [map_add])
      (fun c a h => by
        apply TensorProduct.ext'
        intro b k
        change smashStep (K := K) a b k (Coalgebra.comul (R := K) (c • h)) =
          c • smashStep (K := K) a b k (Coalgebra.comul (R := K) h)
        simp [map_smul])

noncomputable def dualAct {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] :
    DualHopf K H →ₗ[K] (A ⊗[K] H) →ₗ[K] (A ⊗[K] H) :=
  { toFun := fun f =>
      LinearMap.lTensor A
        ((TensorProduct.rid K H).toLinearMap.comp
          ((LinearMap.lTensor H f.ofConv).comp (Coalgebra.comul (R := K))))
    map_add' := fun f g => by
      apply TensorProduct.ext'
      intro a h
      simp only [LinearMap.add_apply, LinearMap.lTensor_tmul, LinearMap.comp_apply]
      rw [← TensorProduct.tmul_add]
      congr 1
      rw [← map_add]
      congr 1
      induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ => simp
      | add x y _ _ => simp
    map_smul' := fun c f => by
      apply TensorProduct.ext'
      intro a h
      simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.lTensor_tmul,
        LinearMap.comp_apply]
      rw [← TensorProduct.tmul_smul]
      congr 1
      rw [← map_smul]
      congr 1
      induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
      | zero => simp
      | tmul h₁ h₂ => simp
      | add x y _ _ => simp }

abbrev DoubleSmash (K H A : Type*) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] :=
  (A ⊗[K] H) ⊗[K] DualHopf K H

noncomputable def doubleSmashStep {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] [HModuleAlgebra K H A]
    (x y : A ⊗[K] H) (g : DualHopf K H) :
    (DualHopf K H ⊗[K] DualHopf K H) →ₗ[K] DoubleSmash K H A :=
  TensorProduct.lift <|
    LinearMap.mk₂ K
      (fun f₁ f₂ =>
        smashMul (K := K) (H := H) (A := A) x (dualAct (K := K) (H := H) (A := A) f₁ y) ⊗ₜ[K]
          (f₂ * g))
      (fun _ _ _ => by simp [map_add, TensorProduct.add_tmul])
      (fun _ _ _ => by simp [TensorProduct.smul_tmul'])
      (fun _ _ _ => by simp [add_mul, TensorProduct.tmul_add])
      (fun _ _ _ => by simp [smul_mul_assoc, TensorProduct.tmul_smul])

noncomputable def doubleSmashMul {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [FiniteDimensional K H] [Ring A] [Algebra K A] [HModuleAlgebra K H A] :
    DoubleSmash K H A →ₗ[K] DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
  have hdst : ∀ (x y : A ⊗[K] H) (g f₁ f₂ : DualHopf K H),
      doubleSmashStep (K := K) x y g (f₁ ⊗ₜ[K] f₂) =
        smashMul (K := K) (H := H) (A := A) x (dualAct (K := K) (H := H) (A := A) f₁ y) ⊗ₜ[K]
          (f₂ * g) := fun _ _ _ _ _ => rfl
  TensorProduct.lift <|
    LinearMap.mk₂ K
      (fun x f =>
        TensorProduct.lift <|
          LinearMap.mk₂ K
            (fun y g => doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f))
            (fun y₁ y₂ g => by
              induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
              | zero => simp
              | tmul f₁ f₂ => simp [hdst, map_add, TensorProduct.add_tmul]
              | add u v hu hv => simp [hu, hv]; abel)
            (fun c y g => by
              induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
              | zero => simp
              | tmul f₁ f₂ => simp [hdst, TensorProduct.smul_tmul']
              | add u v hu hv => simp [hu, hv, smul_add])
            (fun y g₁ g₂ => by
              induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
              | zero => simp
              | tmul f₁ f₂ => simp [hdst, mul_add, TensorProduct.tmul_add]
              | add u v hu hv => simp [hu, hv]; abel)
            (fun c y g => by
              induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
              | zero => simp
              | tmul f₁ f₂ => simp [hdst, mul_smul_comm, TensorProduct.tmul_smul]
              | add u v hu hv => simp [hu, hv, smul_add]))
      (fun x₁ x₂ f => by
        apply TensorProduct.ext'
        intro y g
        change doubleSmashStep (K := K) (x₁ + x₂) y g (dualComul (K := K) (H := H) f) =
          doubleSmashStep (K := K) x₁ y g (dualComul (K := K) (H := H) f) +
          doubleSmashStep (K := K) x₂ y g (dualComul (K := K) (H := H) f)
        induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
        | zero => simp
        | tmul f₁ f₂ => simp [hdst, map_add, TensorProduct.add_tmul]
        | add u v hu hv => simp [hu, hv]; abel)
      (fun c x f => by
        apply TensorProduct.ext'
        intro y g
        change doubleSmashStep (K := K) (c • x) y g (dualComul (K := K) (H := H) f) =
          c • doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f)
        induction dualComul (K := K) (H := H) f using TensorProduct.induction_on with
        | zero => simp
        | tmul f₁ f₂ => simp [hdst, TensorProduct.smul_tmul']
        | add u v hu hv => simp [hu, hv, smul_add])
      (fun x f₁ f₂ => by
        apply TensorProduct.ext'
        intro y g
        change doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) (f₁ + f₂)) =
          doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f₁) +
          doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f₂)
        simp [map_add])
      (fun c x f => by
        apply TensorProduct.ext'
        intro y g
        change doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) (c • f)) =
          c • doubleSmashStep (K := K) x y g (dualComul (K := K) (H := H) f)
        simp [map_smul])

noncomputable def embedA {K H A : Type*} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] : A →ₗ[K] DoubleSmash K H A :=
  { toFun := fun a => (a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : DualHopf K H)
    map_add' := fun a b => by simp [TensorProduct.add_tmul]
    map_smul' := fun c a => by simp [TensorProduct.smul_tmul'] }

theorem main :
    ∀ (K H A : Type) [Field K] [IsAlgClosed K]
      [Ring H] [HopfAlgebra K H] [FiniteDimensional K H]
      [IsSemisimpleRing H] [IsSemisimpleRing (DualHopf K H)]
      [Ring A] [Algebra K A] [FiniteDimensional K A]
      [HModuleAlgebra K H A],
      ∃ N : Submodule K (DoubleSmash K H A),
        (∀ b z, z ∈ N →
          doubleSmashMul (embedA (K := K) (H := H) b) z ∈ N ∧
          doubleSmashMul z (embedA (K := K) (H := H) b) ∈ N) ∧
        IsCompl (LinearMap.range (embedA (K := K) (H := H) (A := A))) N := by
  sorry

end OMA.S_mo_38035
