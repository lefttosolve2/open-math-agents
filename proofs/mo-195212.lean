import OMAStatements.S_mo_195212
import Mathlib

open scoped Classical

namespace OMA.S_mo_195212

theorem range_finite (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.Etale (ZMod 2) A]
    (g : A →ₐ[ZMod 2] ResidueField) : (Set.range g).Finite := by
  haveI : Algebra.FiniteType (ZMod 2) A := inferInstance
  haveI h1 : Algebra.FiniteType (ZMod 2) g.range := Algebra.FiniteType.of_surjective
    (g.rangeRestrict) g.rangeRestrict_surjective
  haveI : Algebra.IsIntegral (ZMod 2) g.range :=
    Algebra.IsIntegral.of_injective g.range.val Subtype.val_injective
  haveI : Module.Finite (ZMod 2) g.range := Algebra.IsIntegral.finite
  haveI : Finite g.range := Module.finite_of_finite (ZMod 2)
  rw [← AlgHom.coe_range]
  exact Set.toFinite _

noncomputable def shiftHom : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
    MvPolynomial ResidueField ResidueField :=
  MvPolynomial.aeval (fun c => MvPolynomial.X c + MvPolynomial.C c)

noncomputable def unshiftHom : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
    MvPolynomial ResidueField ResidueField :=
  MvPolynomial.aeval (fun c => MvPolynomial.X c - MvPolynomial.C c)

theorem shift_inj : Function.Injective shiftHom := by
  have hc : unshiftHom.comp shiftHom = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro c
    simp [shiftHom, unshiftHom]
  intro a b hab
  have h3 := congrArg unshiftHom hab
  have h2 : ∀ p, unshiftHom (shiftHom p) = p := fun p => by
    exact AlgHom.congr_fun hc p
  rw [h2, h2] at h3
  exact h3

end OMA.S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  refine ⟨OMA.S_mo_195212.shiftHom, OMA.S_mo_195212.shift_inj, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hfin := OMA.S_mo_195212.range_finite A g
  obtain ⟨c, hc⟩ : ∃ c : OMA.S_mo_195212.ResidueField, c ∉ Set.range g :=
    by
      by_contra hcon
      push_neg at hcon
      have : (Set.univ : Set OMA.S_mo_195212.ResidueField).Finite := by
        have : Set.range g = Set.univ := Set.eq_univ_of_forall hcon
        rw [← this]; exact hfin
      exact Set.infinite_univ this
  have h1 := hh (MvPolynomial.X c)
  have h2 := congrArg (fun q => MvPolynomial.coeff 0 q) h1
  simp only [MvPolynomial.coeff_map] at h2
  apply hc
  refine ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X c)), ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [h2]
  simp [OMA.S_mo_195212.shiftHom, MvPolynomial.coeff_X', MvPolynomial.coeff_C]
