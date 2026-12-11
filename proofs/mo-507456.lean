import OMAStatements.S_mo_507456

open OMA.S_mo_507456
open scoped TensorProduct nonZeroDivisors

namespace OMA.P_mo_507456

universe u

set_option maxHeartbeats 1500000 in
theorem model (R A : Type u) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra (FractionRing R) A]
    [Algebra.Smooth (FractionRing R) A] : HasSmoothAffineModel R A := by
  classical
  let K := FractionRing R
  obtain ⟨C, A₀, _, _, hC, hA₀, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg R K A
  obtain ⟨s, hs⟩ := hC
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) s
  let r : R := b
  have hr : algebraMap R K r ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
      (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let L := Localization.Away r
  let f : L →ₐ[R] K := IsLocalization.Away.liftAlgHom r
    (f := IsScalarTower.toAlgHom R R K) (isUnit_iff_ne_zero.mpr hr)
  have hf : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r) f.toRingHom).mpr
    intro x y
    change algebraMap R L x = algebraMap R L y ↔ f (algebraMap R L x) = f (algebraMap R L y)
    rw [f.commutes, f.commutes]
    exact ⟨fun h => by simpa using congrArg f h, fun h => congrArg (algebraMap R L) (IsFractionRing.injective R K h)⟩
  let D := f.range
  have hCD : C ≤ D := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨a, ha⟩ := hb z hz
    rw [Algebra.smul_def] at ha
    change algebraMap R K a = algebraMap R K r * z at ha
    change z ∈ f.range
    refine ⟨algebraMap R L a * IsLocalization.Away.invSelf r, ?_⟩
    change f (algebraMap R L a * IsLocalization.Away.invSelf r) = z
    have hi := congrArg f (IsLocalization.Away.mul_invSelf (S := L) r)
    simp only [map_mul, AlgHom.coe_toRingHom, f.commutes, map_one] at hi ⊢
    apply mul_left_cancel₀ hr
    calc
      algebraMap R K r * (algebraMap R K a * f (IsLocalization.Away.invSelf r)) =
          algebraMap R K a * (algebraMap R K r * f (IsLocalization.Away.invSelf r)) := by ring
      _ = algebraMap R K r * z := by rw [hi, mul_one, ha]
  letI : IsLocalization.Away r D := IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers r) (AlgEquiv.ofInjective f hf)
  letI : Algebra.Smooth R D := Algebra.Smooth.of_isLocalization_Away r
  letI : Algebra C D := (Subalgebra.inclusion hCD).toRingHom.toAlgebra
  letI : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower C D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := D ⊗[C] A₀
  letI : Algebra.Smooth D B := Algebra.Smooth.baseChange C A₀ D
  haveI : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Smooth R B := Algebra.Smooth.comp R D B
  refine ⟨B, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  letI : _root_.TensorProduct.CompatibleSMul R D K B :=
    IsLocalization.tensorProduct_compatibleSMul (Submonoid.powers r) D K B
  exact (Algebra.TensorProduct.equivOfCompatibleSMul R D K K B).symm.trans
    ((Algebra.TensorProduct.cancelBaseChange C D K K A₀).trans e.symm)

end OMA.P_mo_507456

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507456.main) := by
  rintro ⟨R, _, _, _, A, _, _, h, hn⟩
  letI : Algebra.Smooth (FractionRing R) A := h.1
  exact hn (OMA.P_mo_507456.model R A)
