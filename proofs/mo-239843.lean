import OMAStatements.S_mo_239843

/-!
# Proof of MathOverflow 239843: Effective Descent of Modules for 1-Truncated Cosimplicial Algebras

We prove all four parts of `OMA.S_mo_239843.main`:
1. Exactness equivalence for the unit `η_M : M → ker(d₁ ⊗ id - d₀ ⊗ id)`.
2. Necessity of universal injectivity of `A → B₀`.
3. Sufficiency of a split retraction `r : B₀ →ₗ[A] A` together with a contracting homotopy
   `h : B₁ →ₗ[A] B₀` for `η_M` and universal injectivity.
4. Effective descent in the split 0-coskeleton case (`descentComparison D` is bijective).
-/

namespace OMA.S_mo_239843.Proof

open OMA.S_mo_239843
open scoped TensorProduct

private lemma part1_unit_bijective_iff
    (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (unitMap B M) ↔
    (Function.Injective (baseChangeMap A B₀ M) ∧
      LinearMap.range (baseChangeMap A B₀ M) = LinearMap.ker (cosimplicialDiff B M)) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ h
      apply hinj
      ext1
      exact h
    · ext x
      constructor
      · rintro ⟨m, rfl⟩
        exact (unitMap B M m).2
      · intro hx
        rcases hsurj ⟨x, hx⟩ with ⟨m, hm⟩
        exact ⟨m, congrArg Subtype.val hm⟩
  · rintro ⟨hinj, hex⟩
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ h
      apply hinj
      exact congrArg Subtype.val h
    · rintro ⟨x, hx⟩
      have hx' : x ∈ LinearMap.range (baseChangeMap A B₀ M) := by
        rw [hex]
        exact hx
      rcases hx' with ⟨m, rfl⟩
      exact ⟨m, rfl⟩

private lemma part2_universal_inj_of_unit_inj
    (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (hinj : ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Injective (unitMap B M)) :
    IsUniversallyInjective A B₀ := by
  intro M _ _ m₁ m₂ h
  apply hinj M
  ext1
  exact h

private lemma part3_split_unit_bijective
    (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (r : B₀ →ₗ[A] A) (h : B₁ →ₗ[A] B₀)
    (hr : ∀ a : A, r (algebraMap A B₀ a) = a)
    (hd₁ : ∀ b : B₀, h (B.d₁ b) = b)
    (hd₀ : ∀ b : B₀, h (B.d₀ b) = algebraMap A B₀ (r b)) :
    IsUniversallyInjective A B₀ ∧
    ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (unitMap B M) := by
  have huniv : IsUniversallyInjective A B₀ := by
    intro M _ _
    let ret : B₀ ⊗[A] M →ₗ[A] M :=
      (TensorProduct.lid A M).toLinearMap.comp (LinearMap.rTensor M r)
    have hret : ∀ m : M, ret (baseChangeMap A B₀ M m) = m := by
      intro m
      simp only [ret, baseChangeMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      have hr1 : r 1 = 1 := by
        have := hr 1
        simpa using this
      rw [hr1, one_smul]
    intro m₁ m₂ hm
    have := congrArg ret hm
    rwa [hret m₁, hret m₂] at this
  refine ⟨huniv, ?_⟩
  intro M _ _
  rw [part1_unit_bijective_iff]
  refine ⟨huniv M, ?_⟩
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    exact (unitMap B M m).2
  · intro hx
    rw [LinearMap.mem_ker, cosimplicialDiff, LinearMap.sub_apply, sub_eq_zero] at hx
    have hcomp1 : h.comp B.d₁.toLinearMap = LinearMap.id := by
      ext b
      exact hd₁ b
    have hcomp0 : h.comp B.d₀.toLinearMap = (Algebra.linearMap A B₀).comp r := by
      ext b
      exact hd₀ b
    have hbase : ((LinearMap.rTensor M (Algebra.linearMap A B₀)).comp
        (LinearMap.rTensor M r)) x =
        baseChangeMap A B₀ M
          ((TensorProduct.lid A M).toLinearMap ((LinearMap.rTensor M r) x)) := by
      let f₁ : B₀ ⊗[A] M →ₗ[A] B₀ ⊗[A] M :=
        (LinearMap.rTensor M (Algebra.linearMap A B₀)).comp (LinearMap.rTensor M r)
      let f₂ : B₀ ⊗[A] M →ₗ[A] B₀ ⊗[A] M :=
        (baseChangeMap A B₀ M).comp ((TensorProduct.lid A M).toLinearMap.comp (LinearMap.rTensor M r))
      change f₁ x = f₂ x
      have heq : f₁ = f₂ := by
        apply TensorProduct.ext'
        intro b m
        simp only [f₁, f₂, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, baseChangeMap,
          LinearMap.coe_mk, AddHom.coe_mk, Algebra.linearMap_apply]
        rw [← mul_one ((algebraMap A B₀) (r b)), ← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [heq]
    have hx_app := congrArg (LinearMap.rTensor M h) hx
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp1, LinearMap.rTensor_id,
      LinearMap.id_apply] at hx_app
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp0, LinearMap.rTensor_comp,
      hbase] at hx_app
    exact ⟨(TensorProduct.lid A M).toLinearMap ((LinearMap.rTensor M r) x), hx_app.symm⟩

private lemma part4_split_effective_descent
    (A B₀ M₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀]
    (D : DescentDatum0Cusk A B₀ M₀)
    (r : B₀ →ₗ[A] A) (hr1 : r 1 = 1) :
    Function.Bijective (descentComparison D) := by
  let retM₀ : B₀ ⊗[A] M₀ →ₗ[A] M₀ :=
    (TensorProduct.lid A M₀).toLinearMap.comp (LinearMap.rTensor M₀ r)
  let p : M₀ →ₗ[A] M₀ := retM₀.comp (D.c.restrictScalars A)
  have hp_mem : ∀ m : M₀, D.c (p m) = (1 : B₀) ⊗ₜ[A] p m := by
    intro m
    let evalCocycle : B₀ ⊗[A] (B₀ ⊗[A] M₀) →ₗ[A] B₀ ⊗[A] M₀ :=
      (TensorProduct.lid A (B₀ ⊗[A] M₀)).toLinearMap.comp (LinearMap.rTensor (B₀ ⊗[A] M₀) r)
    have hL : (D.c.restrictScalars A).comp retM₀ =
        evalCocycle.comp (LinearMap.lTensor B₀ (D.c.restrictScalars A)) := by
      apply TensorProduct.ext'
      intro b m'
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, retM₀,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        evalCocycle, LinearMap.lTensor_tmul]
      rw [← algebraMap_smul B₀ (r b) m', map_smul, algebraMap_smul]
    have hR : (baseChangeMap A B₀ M₀).comp retM₀ =
        evalCocycle.comp
          ((TensorProduct.assoc A B₀ B₀ M₀).toLinearMap.comp
            (LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
              (TensorProduct.rid A B₀).symm.toLinearMap))) := by
      apply TensorProduct.ext'
      intro b m'
      simp only [LinearMap.comp_apply, baseChangeMap, LinearMap.coe_mk, AddHom.coe_mk,
        retM₀, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        evalCocycle, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
        Algebra.linearMap_apply, map_one, TensorProduct.assoc_tmul]
      simp [TensorProduct.tmul_smul]
    have hcoc := congrArg evalCocycle (D.cocycle m)
    have hL_app : D.c (p m) = evalCocycle ((LinearMap.lTensor B₀ (D.c.restrictScalars A)) (D.c m)) :=
      congrArg (fun (f : B₀ ⊗[A] M₀ →ₗ[A] B₀ ⊗[A] M₀) => f (D.c m)) hL
    have hR_app : (1 : B₀) ⊗ₜ[A] p m =
        evalCocycle ((TensorProduct.assoc A B₀ B₀ M₀).toLinearMap
          ((LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
            (TensorProduct.rid A B₀).symm.toLinearMap)) (D.c m))) :=
      congrArg (fun (f : B₀ ⊗[A] M₀ →ₗ[A] B₀ ⊗[A] M₀) => f (D.c m)) hR
    rw [hL_app, hcoc, ← hR_app]
  let pSub : M₀ →ₗ[A] descendedSubmodule D :=
    { toFun := fun m => ⟨p m, hp_mem m⟩
      map_add' := fun x y => by ext1; exact p.map_add x y
      map_smul' := fun a x => by ext1; exact p.map_smul a x }
  let inv : M₀ →ₗ[A] B₀ ⊗[A] descendedSubmodule D :=
    (LinearMap.lTensor B₀ pSub).comp (D.c.restrictScalars A)
  have hcomp_left : ∀ m : M₀, (descentComparison D) (inv m) = m := by
    intro m
    let evalId : B₀ ⊗[A] (B₀ ⊗[A] M₀) →ₗ[A] B₀ ⊗[A] M₀ :=
      LinearMap.lTensor B₀ retM₀
    have hL_id : evalId.comp (LinearMap.lTensor B₀ (D.c.restrictScalars A)) =
        LinearMap.lTensor B₀ p := by
      apply TensorProduct.ext'
      intro b m'
      simp [evalId, p]
    have hR_id : evalId.comp
        ((TensorProduct.assoc A B₀ B₀ M₀).toLinearMap.comp
          (LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
            (TensorProduct.rid A B₀).symm.toLinearMap))) =
        LinearMap.id := by
      apply TensorProduct.ext'
      intro b m'
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
        map_one, TensorProduct.assoc_tmul, evalId, retM₀, TensorProduct.lid_tmul,
        hr1, one_smul, LinearMap.id_apply]
    have hcoc := congrArg evalId (D.cocycle m)
    have hp_c : (LinearMap.lTensor B₀ p) (D.c m) = D.c m := by
      calc (LinearMap.lTensor B₀ p) (D.c m)
          = evalId ((LinearMap.lTensor B₀ (D.c.restrictScalars A)) (D.c m)) :=
              (congrArg (fun (f : B₀ ⊗[A] M₀ →ₗ[A] B₀ ⊗[A] M₀) => f (D.c m)) hL_id).symm
        _ = evalId ((TensorProduct.assoc A B₀ B₀ M₀).toLinearMap
              ((LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
                (TensorProduct.rid A B₀).symm.toLinearMap)) (D.c m))) := hcoc
        _ = D.c m :=
              congrArg (fun (f : B₀ ⊗[A] M₀ →ₗ[A] B₀ ⊗[A] M₀) => f (D.c m)) hR_id
    have hact : ((descentComparison D).restrictScalars A).comp (LinearMap.lTensor B₀ pSub) =
        (actionMul A B₀ M₀).comp (LinearMap.lTensor B₀ p) := by
      apply TensorProduct.ext'
      intro b m'
      rfl
    calc (descentComparison D) (inv m)
        = (((descentComparison D).restrictScalars A).comp (LinearMap.lTensor B₀ pSub)) (D.c m) := rfl
      _ = (actionMul A B₀ M₀) ((LinearMap.lTensor B₀ p) (D.c m)) :=
          congrArg (fun (f : B₀ ⊗[A] M₀ →ₗ[A] M₀) => f (D.c m)) hact
      _ = actionMul A B₀ M₀ (D.c m) := by rw [hp_c]
      _ = m := D.mul_c m
  have hcomp_right : ∀ x : B₀ ⊗[A] descendedSubmodule D, inv (descentComparison D x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      have hm_eq : D.c m.1 = (1 : B₀) ⊗ₜ[A] m.1 := m.2
      have hdc : D.c (b • m.1) = b ⊗ₜ[A] m.1 := by
        rw [map_smul, hm_eq, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hpm : pSub m.1 = m := by
        ext1
        change retM₀ (D.c m.1) = m.1
        rw [hm_eq]
        simp [retM₀, hr1]
      change (LinearMap.lTensor B₀ pSub) (D.c (b • m.1)) = b ⊗ₜ[A] m
      rw [hdc, LinearMap.lTensor_tmul, hpm]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  exact Function.bijective_iff_has_inverse.mpr ⟨inv, hcomp_right, hcomp_left⟩

end OMA.S_mo_239843.Proof

theorem OMA.solution : type_of% @OMA.S_mo_239843.main :=
  ⟨OMA.S_mo_239843.Proof.part1_unit_bijective_iff,
   OMA.S_mo_239843.Proof.part2_universal_inj_of_unit_inj,
   OMA.S_mo_239843.Proof.part3_split_unit_bijective,
   OMA.S_mo_239843.Proof.part4_split_effective_descent⟩
