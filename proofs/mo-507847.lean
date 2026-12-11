import OMAStatements.S_mo_507847
import Mathlib

-- Problem: mo-507847
-- Upstream: https://mathoverflow.net/questions/507847
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_507847

open OMA.S_mo_507847
open scoped TensorProduct

lemma arrows (S : Type*) [CommRing S] (m n : Mat₂ S) :
    Function.Bijective (matrixToBundleArrow (m := m) (n := n)) := by
  let e : GL₂ S ≃* ((Fin 2 → S) ≃ₗ[S] (Fin 2 → S)) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv S (Fin 2 → S))
  constructor
  · intro g h H
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val H
  · intro f
    let g : GL₂ S := e.symm f.val
    have he : e g = f.val := e.apply_symm_apply _
    have hc (j : Fin 2) : ((g : Mat₂ S) * m).col j = n.col j := by
      calc
        ((g : Mat₂ S) * m).col j = (g : Mat₂ S).mulVec (m.col j) := by
          rw [← Matrix.mulVec_single_one ((g : Mat₂ S) * m) j,
            ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
        _ = e g (m.col j) := rfl
        _ = n.col j := by rw [he]; exact f.property j
    have hg : (g : Mat₂ S) * m = n := by
      apply Matrix.ext
      intro i j
      exact congrFun (hc j) i
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    exact he

lemma units_of_nil_sub {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    {x y : R} (h : IsNilpotent (x - y)) (hy : IsUnit (algebraMap R C y)) :
    IsUnit (algebraMap R C x) := by
  have h' := (h.map (algebraMap R C)).isUnit_add_left_of_commute hy (Commute.all _ _)
  simpa [map_sub] using h'

universe u

lemma away_equiv {R : Type u} [CommRing R] (x y : R) (h : IsNilpotent (x - y)) :
    Nonempty (Localization.Away x ≃ₐ[R] Localization.Away y) := by
  let A := Localization.Away x
  let B := Localization.Away y
  have h' : IsNilpotent (y - x) := by
    simpa only [neg_sub] using h.neg
  have hxA : IsUnit (algebraMap R A x) := IsLocalization.Away.algebraMap_isUnit x
  have hyB : IsUnit (algebraMap R B y) := IsLocalization.Away.algebraMap_isUnit y
  have hyA : IsUnit (algebraMap R A y) := units_of_nil_sub h' hxA
  have hxB : IsUnit (algebraMap R B x) := units_of_nil_sub h hyB
  let M := Submonoid.powers x ⊔ Submonoid.powers y
  have aux (C : Type u) [CommRing C] [Algebra R C]
      (hx : IsUnit (algebraMap R C x)) (hy : IsUnit (algebraMap R C y)) :
      M ≤ (IsUnit.submonoid C).comap (algebraMap R C) := by
    apply sup_le
    · exact Submonoid.powers_le.mpr hx
    · exact Submonoid.powers_le.mpr hy
  let _ : IsLocalization M A := IsLocalization.of_le (Submonoid.powers x) M le_sup_left
    (fun r hr => aux A hxA hyA hr)
  let _ : IsLocalization M B := IsLocalization.of_le (Submonoid.powers y) M le_sup_right
    (fun r hr => aux B hxB hyB hr)
  exact ⟨IsLocalization.algEquiv M A B⟩

lemma locally (R : Type*) [CommRing R] (E : Type*) [AddCommGroup E]
    [Module (DualNumber R) E] (h : LocallyFreeRankTwo (DualNumber R) E)
    (sections : Fin 2 → E) : IsLocallyRepresented (R := R) E sections := by
  intro p
  let D := DualNumber R
  let q := PrimeSpectrum.comap (TrivSqZeroExt.fstHom R R R).toRingHom p
  obtain ⟨s, hs, ⟨f⟩⟩ := h q
  refine ⟨s.fst, hs, ?_⟩
  let a : D := algebraMap R D s.fst
  let A := Localization.Away s
  let B := Localization.Away a
  have hnil : IsNilpotent (s - a) := by
    apply TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr
    change IsNilpotent (s.fst - s.fst)
    simp
  obtain ⟨e⟩ := away_equiv s a hnil
  let f' : (B ⊗[D] E) ≃ₗ[D] (Fin 2 → B) :=
    (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl D E)).trans
      ((f.restrictScalars D).trans (LinearEquiv.piCongrRight fun _ => e.toLinearEquiv))
  let fB := f'.extendScalarsOfIsLocalization (Submonoid.powers a) B
  refine ⟨Matrix.of (fun i j => fB ((1 : B) ⊗ₜ[D] sections j) i), fB.symm, ?_⟩
  intro j
  exact fB.symm_apply_apply _

end OMA.Aux_mo_507847

theorem OMA.solution : type_of% @OMA.S_mo_507847.main := by
  intro R _ _
  exact ⟨OMA.Aux_mo_507847.arrows (DualNumber R), OMA.Aux_mo_507847.locally R⟩
