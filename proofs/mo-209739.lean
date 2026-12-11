import OMAStatements.S_mo_209739

open scoped TensorProduct

namespace OMA.Solution209739

open Algebra.TensorProduct (productMap)

variable {k B C : Type*} [Field k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

private theorem points_ext [IsAlgClosed k] [Algebra.FiniteType k B] [IsReduced B]
    {u v : B} (h : ∀ p : B →ₐ[k] k, p u = p v) : u = v := by
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  apply sub_eq_zero.mp
  have hm : u - v ∈ (⊥ : Ideal B).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro I hI
    let : I.IsMaximal := hI.2
    let : Field (B ⧸ I) := Ideal.Quotient.field I
    let : Module.Finite k (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
    let p : (B ⧸ I) →ₐ[k] k := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply p.injective
    change (p.comp (Ideal.Quotient.mkₐ k I)) (u - v) = p 0
    rw [map_sub, h, sub_self, map_zero]
  rwa [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hm

private noncomputable def evalLeft (p : B →ₐ[k] k) : B ⊗[k] C →ₐ[k] C :=
  (Algebra.TensorProduct.lid k C).toAlgHom.comp
    (Algebra.TensorProduct.map p (AlgHom.id k C))

private theorem evalLeft_tmul (p : B →ₐ[k] k) (b : B) (c : C) :
    evalLeft p (b ⊗ₜ[k] c) = p b • c := by
  simp [evalLeft, Algebra.TensorProduct.lid_tmul]

private theorem comp_evalLeft (p : B →ₐ[k] k) (q : C →ₐ[k] k) :
    q.comp (evalLeft p) = productMap p q := by
  apply Algebra.TensorProduct.ext'
  intro b c
  simp [evalLeft_tmul, Algebra.smul_def]

private theorem tensor_points_ext {ι κ : Type*} (p : ι → B →ₐ[k] k) (q : κ → C →ₐ[k] k)
    (hp : ∀ ⦃u v : B⦄, (∀ i, p i u = p i v) → u = v)
    (hq : ∀ ⦃u v : C⦄, (∀ j, q j u = q j v) → u = v)
    {u v : B ⊗[k] C} (h : ∀ i j, productMap (p i) (q j) u = productMap (p i) (q j) v) :
    u = v := by
  classical
  let b := Module.Free.chooseBasis k C
  let e := TensorProduct.equivFinsuppOfBasisRight (M := B) b
  have he (f : B →ₐ[k] k) (t : B ⊗[k] C) (l : Module.Free.ChooseBasisIndex k C) :
      b.repr (evalLeft f t) l = f (e t l) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e, evalLeft_tmul, smul_eq_mul, mul_comm]
    | add x y hx hy => simp [hx, hy]
  apply e.injective
  apply Finsupp.ext
  intro l
  apply hp
  intro i
  rw [← he, ← he]
  suffices hh : evalLeft (p i) u = evalLeft (p i) v by rw [hh]
  apply hq
  intro j
  simpa only [← comp_evalLeft, AlgHom.comp_apply] using h i j

private theorem productMap_map {D E : Type*} [CommRing D] [CommRing E] [Algebra k D]
    [Algebra k E] (p : D →ₐ[k] k) (q : E →ₐ[k] k) (f : B →ₐ[k] D) (g : C →ₐ[k] E) :
    (productMap p q).comp (Algebra.TensorProduct.map f g) =
      productMap (p.comp f) (q.comp g) := by
  apply Algebra.TensorProduct.ext'
  intro b c
  simp

private theorem eval_assoc {D : Type*} [CommRing D] [Algebra k D]
    (p : B →ₐ[k] k) (q : C →ₐ[k] k) (r : D →ₐ[k] k) :
    (productMap p (productMap q r)).comp (Algebra.TensorProduct.assoc k k k B C D).toAlgHom =
      productMap (productMap p q) r := by
  apply Algebra.TensorProduct.ext'
  intro t d
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [mul_assoc]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht]

end OMA.Solution209739

open OMA.S_mo_209739 (IsSchemeAction mulPoint)
open OMA.Solution209739
open Algebra.TensorProduct (productMap)

theorem OMA.solution : type_of% @OMA.S_mo_209739.main := by
  classical
  intro k H A _ _ _ _ _ _ _ _ _ _ _ _ _ m h_unit h_assoc h_regular
  have hTensor {u v : H ⊗[k] A}
      (h : ∀ g x, productMap g x u = productMap g x v) : u = v :=
    tensor_points_ext (fun g : H →ₐ[k] k => g) (fun x : A →ₐ[k] k => x)
      (fun ⦃_ _⦄ h => points_ext (k := k) h) (fun ⦃_ _⦄ h => points_ext (k := k) h) h
  choose F hF using h_regular
  let ρ : A →ₐ[k] H ⊗[k] A :=
    { toFun := F
      map_zero' := by
        apply hTensor
        intro g x
        simp [hF]
      map_one' := by
        apply hTensor
        intro g x
        simp [hF]
      map_add' := by
        intro a b
        apply hTensor
        intro g x
        simp [hF]
      map_mul' := by
        intro a b
        apply hTensor
        intro g x
        simp [hF]
      commutes' := by
        intro c
        apply hTensor
        intro g x
        simp [hF] }
  have hρ (g : H →ₐ[k] k) (x : A →ₐ[k] k) : (productMap g x).comp ρ = m g x :=
    AlgHom.ext fun a => hF a g x
  refine ⟨ρ, ⟨?_, ?_⟩, hρ⟩
  · apply AlgHom.ext
    intro a
    apply points_ext (k := k)
    intro x
    change (x.comp (evalLeft (Bialgebra.counitAlgHom k H))) (ρ a) = x a
    rw [comp_evalLeft, ← AlgHom.comp_apply, hρ, h_unit]
  · apply AlgHom.ext
    intro a
    apply tensor_points_ext (fun g : H →ₐ[k] k => g)
      (fun p : (H →ₐ[k] k) × (A →ₐ[k] k) => productMap p.1 p.2)
      (fun ⦃_ _⦄ h => points_ext (k := k) h)
      (fun ⦃_ _⦄ h => hTensor (fun g x => h (g, x)))
    rintro g ⟨h, x⟩
    change
      (((productMap g (productMap h x)).comp
        (Algebra.TensorProduct.assoc k k k H H A).toAlgHom).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A))) (ρ a) =
      ((productMap g (productMap h x)).comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ρ)) (ρ a)
    rw [eval_assoc, productMap_map, productMap_map, AlgHom.comp_id, AlgHom.comp_id, hρ h x]
    change ((productMap (mulPoint g h) x).comp ρ) a =
      ((productMap g (m h x)).comp ρ) a
    rw [hρ, hρ, h_assoc]
