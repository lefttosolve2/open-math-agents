import OMAStatements.S_mo_386342

open scoped TensorProduct
open TrivSqZeroExt

noncomputable section

namespace OMA.S_mo_386342.Milnor

variable (A : Type*) [CommRing A]
variable {B : Type*} [CommRing B]

private abbrev oppositeInt : ℤᵐᵒᵖ →+* ℤ :=
  (RingHom.id ℤ).fromOpposite (fun a b => mul_comm a b)

local instance (C : Type*) [CommRing C] : Module ℤᵐᵒᵖ (Additive Cˣ) :=
  Module.compHom (Additive Cˣ) oppositeInt

local instance (C : Type*) [CommRing C] : IsCentralScalar ℤ (Additive Cˣ) where
  op_smul_eq_smul _ _ := rfl

private def squareZero : TensorRing A →ₐ[ℤ] TrivSqZeroExt ℤ (Symbols A) :=
  TensorAlgebra.lift ℤ (TrivSqZeroExt.inrHom ℤ (Symbols A))

private theorem squareZero_kills :
    (steinbergIdeal A).ringCon ≤ RingCon.ker (squareZero A).toRingHom := by
  have h : steinbergIdeal A ≤ TwoSidedIdeal.ker (squareZero A).toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨u, v, _, rfl⟩
    change _ ∈ TwoSidedIdeal.ker (squareZero A).toRingHom
    apply (TwoSidedIdeal.mem_ker _).2
    change squareZero A (_ * _) = 0
    rw [map_mul]
    simp only [squareZero, TensorAlgebra.lift_ι_apply]
    exact TrivSqZeroExt.inr_mul_inr ℤ _ _
  intro x y hxy
  exact (RingCon.ker_apply _).2
    ((TwoSidedIdeal.ker_ringCon _).1 ((TwoSidedIdeal.ringCon_le_iff.mp h) hxy))

private def squareZeroQuotient : Ring A →ₐ[ℤ] TrivSqZeroExt ℤ (Symbols A) :=
  RingCon.liftₐ (steinbergIdeal A).ringCon (squareZero A) (squareZero_kills A)

theorem degreeOne_injective : Function.Injective (degreeOne A) := by
  have h : Function.LeftInverse (fun x => (squareZeroQuotient A x).snd) (degreeOne A) := by
    intro x
    change (squareZero A (TensorAlgebra.ι ℤ x)).snd = x
    rw [squareZero, TensorAlgebra.lift_ι_apply]
    rfl
  exact h.injective

def unitsEquiv : Symbols A ≃ₗ[ℤ] K1 A :=
  LinearEquiv.ofInjective (degreeOne A) (degreeOne_injective A)

theorem map_unitsEquiv (f : A →+* B) (x : Symbols A) :
    map A f (unitsEquiv A x) = unitsEquiv B (unitsLinear A f x) := by
  apply Subtype.ext
  change toQuotient A f (TensorAlgebra.ι ℤ x) = degreeOne B (unitsLinear A f x)
  exact congrArg (quotient B) (TensorAlgebra.lift_ι_apply _ _)

end OMA.S_mo_386342.Milnor

namespace OMA.S_mo_386342

open scoped Milnor

private theorem dualHenselian (K : Type*) [Field K] : HenselianLocalRing (DualNumber K) := by
  let A := DualNumber K
  let m := IsLocalRing.maximalIdeal A
  have hsq : m ^ 2 = ⊥ := by
    change (IsLocalRing.maximalIdeal (DualNumber K)) ^ 2 = ⊥
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_pow]
    simp [pow_two]
  let : IsAdicComplete m A :=
    { haus' := fun x hx => by simpa [hsq, SModEq.bot] using hx 2
      prec' := fun f hf => by
        refine ⟨f 2, fun n => ?_⟩
        rcases le_total n 2 with hn | hn
        · exact hf hn
        · have he : f 2 = f n := by simpa [hsq, SModEq.bot] using hf hn
          rw [he]
          exact SModEq.refl _ }
  let : HenselianRing A m := IsAdicComplete.henselianRing A m
  refine { (inferInstance : IsLocalRing A) with is_henselian := ?_ }
  intro f hf a₀ ha₀ hu
  exact HenselianRing.is_henselian (I := m) f hf a₀ ha₀ (hu.map (Ideal.Quotient.mk m))

private theorem two_is_unit : IsUnit (2 : R) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  exact isUnit_iff_ne_zero.mpr (by change (2 : Base) ≠ 0; norm_num)

private def infinitesimalUnit : Rˣ := Units.mkOfMulEqOne (1 + DualNumber.eps)
    (1 - DualNumber.eps) (by
      rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps, sub_zero, sub_add_cancel])

private lemma residue_infinitesimalUnit : Units.map (IsLocalRing.residue R).toMonoidHom
    infinitesimalUnit = 1 := by
  have heps : IsLocalRing.residue R (DualNumber.eps : R) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps]
    exact Ideal.mem_span_singleton_self _
  apply Units.ext
  change IsLocalRing.residue R (1 + DualNumber.eps) = 1
  rw [map_add, map_one, heps, add_zero]

private lemma fst_unit_ne_zero (u : Rˣ) : (u.val : R).fst ≠ 0 :=
  isUnit_iff_ne_zero.mp (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.isUnit)

private def tangent : Additive Rˣ →+ Base where
  toFun u := u.toMul.val.snd / u.toMul.val.fst
  map_zero' := by change (0 : Base) / 1 = 0; simp
  map_add' u v := by
    have hu := fst_unit_ne_zero u.toMul
    have hv := fst_unit_ne_zero v.toMul
    change (u.toMul.val * v.toMul.val).snd / (u.toMul.val * v.toMul.val).fst = _
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    field_simp
    ring

private lemma tangent_infinitesimalUnit : tangent (Additive.ofMul infinitesimalUnit) = 1 := by
  change ((1 + DualNumber.eps : R).snd / (1 + DualNumber.eps : R).fst) = 1
  simp

private def tangentLinear : (Additive Rˣ) →ₗ[ℤ] Base where
  toFun := tangent
  map_add' := tangent.map_add
  map_smul' n x := map_zsmul tangent n x

private def coeffLinear : Coeff →ₗ[ℤ] Base where
  toFun := (PadicInt.Coe.ringHom : Coeff →+* Base)
  map_add' := (PadicInt.Coe.ringHom : Coeff →+* Base).map_add
  map_smul' n x := map_zsmul (PadicInt.Coe.ringHom : Coeff →+* Base) n x

private def detect : (Additive Rˣ) ⊗[ℤ] Coeff →ₗ[ℤ] Base :=
  (LinearMap.mul' ℤ Base).comp
    (TensorProduct.map tangentLinear coeffLinear)

private lemma detect_witness : detect (Additive.ofMul infinitesimalUnit ⊗ₜ[ℤ] (1 : Coeff)) = 1 := by
  change (LinearMap.mul' ℤ Base)
    (TensorProduct.map tangentLinear coeffLinear
      (Additive.ofMul infinitesimalUnit ⊗ₜ[ℤ] (1 : Coeff))) = 1
  rw [TensorProduct.map_tmul]
  change tangent (Additive.ofMul infinitesimalUnit) * ((1 : Coeff) : Base) = 1
  rw [tangent_infinitesimalUnit, PadicInt.coe_one, mul_one]

private lemma residue_tensor_noninjective : ¬ Function.Injective residueTensor := by
  intro hinj
  let u := Additive.ofMul infinitesimalUnit
  let x : Milnor.K1 R ⊗[ℤ] Coeff := Milnor.unitsEquiv R u ⊗ₜ[ℤ] 1
  have hr : Milnor.unitsLinear R (IsLocalRing.residue R) u = 0 :=
    congrArg Additive.ofMul residue_infinitesimalUnit
  have hx : x = 0 := by
    apply hinj
    rw [map_zero]
    change TensorProduct.map _ _ (Milnor.unitsEquiv R u ⊗ₜ[ℤ] 1) = 0
    rw [TensorProduct.map_tmul, Milnor.map_unitsEquiv, hr, map_zero, TensorProduct.zero_tmul]
  let check : Milnor.K1 R ⊗[ℤ] Coeff →ₗ[ℤ] Base :=
    detect.comp (TensorProduct.map (Milnor.unitsEquiv R).symm.toLinearMap
      (LinearMap.id : Coeff →ₗ[ℤ] Coeff))
  have hcheck : check x = 1 := by
    change detect (TensorProduct.map _ _ (Milnor.unitsEquiv R u ⊗ₜ[ℤ] 1)) = 1
    rw [TensorProduct.map_tmul]
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
      using detect_witness
  rw [hx, map_zero] at hcheck
  exact zero_ne_one hcheck

end OMA.S_mo_386342

open OMA.S_mo_386342 in
theorem OMA.solution : type_of% @OMA.S_mo_386342.main :=
  ⟨dualHenselian _, two_is_unit, residue_tensor_noninjective⟩
