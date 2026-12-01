import OMAStatements.S_mo_417227
import Mathlib

open CategoryTheory Limits Pretriangulated DerivedCategory HomologicalComplex
open OMA.S_mo_417227

universe w v u

namespace OMA.P_mo_417227

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The connecting map of a short exact sequence whose epimorphism has no section is nonzero
in the derived category. -/
lemma delta_ne_zero {S : ShortComplex C} (hS : S.ShortExact)
    (h : ∀ s : S.X₃ ⟶ S.X₂, s ≫ S.g ≠ 𝟙 _) : hS.singleδ ≠ 0 := by
  intro h0
  obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished
    (𝟙 ((singleFunctor C 0).obj S.X₃)) (by change _ ≫ hS.singleδ = 0; rw [h0, comp_zero])
  obtain ⟨s, rfl⟩ := (singleFunctor C 0).map_surjective g'
  apply h s
  apply (singleFunctor C 0).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp]
  exact hg'.symm

/-- The connecting map of a short exact sequence is killed by every map to a shift of an
injective object placed in degree zero. -/
lemma ghost {I : C} [Injective I] {S : ShortComplex C} (hS : S.ShortExact) (i : ℤ)
    (g : ((singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ ⟶ ((singleFunctor C 0).obj I)⟦i⟧) :
    hS.singleδ ≫ g = 0 := by
  by_cases hi : 0 < i
  · let s := ((singleFunctors C).shiftIso i (-i) 0 (by simp)).app I
    rw [← cancel_mono s.hom, zero_comp]
    have : ((CochainComplex.singleFunctor C 0).obj S.X₃).IsStrictlyGE 0 := inferInstance
    exact to_singleFunctor_obj_eq_zero_of_injective
      (K := (CochainComplex.singleFunctor C 0).obj S.X₃) (I := I) (i := -i) _ 0 (by lia)
  · have h1 : TStructure.t.IsLE (((singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧) (-1) :=
      TStructure.t.isLE_shift _ 0 1 (-1) (by simp)
    have h2 : TStructure.t.IsGE (((singleFunctor C 0).obj I)⟦i⟧) (-i) :=
      TStructure.t.isGE_shift _ 0 i (-i) (by simp)
    rw [TStructure.t.zero g (-1) (-i) (by lia), comp_zero]

/-- An injective cogenerator of the abelian category, placed in degree zero, is a cogenerator
of the derived category in the sense of the post. -/
lemma cogen {I : C} [Injective I] (hI : ∀ A : C, (∀ g : A ⟶ I, g = 0) → IsZero A)
    (Y : DerivedCategory C)
    (hY : ∀ (i : ℤ) (g : Y ⟶ ((singleFunctor C 0).obj I)⟦i⟧), g = 0) : IsZero Y := by
  have key : ∀ n : ℤ, IsZero ((homologyFunctor C n).obj Y) := by
    intro n
    let K := Q.objPreimage Y
    let e : Q.obj K ≅ Y := Q.objObjPreimageIso Y
    have hK : IsZero (K.homology n) := by
      apply hI
      intro χ
      let ψ : K.opcycles n ⟶ I := Injective.factorThru χ (K.homologyι n)
      have hψ : K.homologyι n ≫ ψ = χ := Injective.comp_factorThru _ _
      let F : K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj I :=
        mkHomToSingle (K.pOpcycles n ≫ ψ) (by
          intro j hj
          simp)
      let s := ((singleFunctors C).shiftIso (-n) n 0 (by simp)).app I
      have h0 : (Q.map F : Q.obj K ⟶ (singleFunctor C n).obj I) = 0 := by
        let G : Q.obj K ⟶ ((singleFunctor C 0).obj I)⟦-n⟧ := Q.map F ≫ s.inv
        have hG : G = 0 :=
          (cancel_epi e.inv).1 ((hY (-n) (e.inv ≫ G)).trans comp_zero.symm)
        exact (cancel_mono s.inv).1 (hG.trans zero_comp.symm)
      have h1 : homologyMap F n = 0 := by
        have := homologyFunctorFactors_hom_naturality F n
        rw [show Q.map F = 0 from h0, Functor.map_zero, zero_comp] at this
        exact (cancel_epi ((homologyFunctorFactors C n).hom.app K)).1
          (this.symm.trans comp_zero.symm)
      have h2 : opcyclesMap F n = ψ ≫ (singleObjOpcyclesSelfIso (ComplexShape.up ℤ) n I).hom := by
        rw [← cancel_epi (K.pOpcycles n),
          ← cancel_mono (singleObjOpcyclesSelfIso (ComplexShape.up ℤ) n I).inv, p_opcyclesMap,
          mkHomToSingle_f]
        simp [pOpcycles_singleObjOpcyclesSelfIso_inv]
      have h3 := homologyι_naturality F n
      rw [h1, zero_comp, h2, ← Category.assoc, hψ] at h3
      rw [← cancel_mono (singleObjOpcyclesSelfIso (ComplexShape.up ℤ) n I).hom, zero_comp]
      exact h3.symm
    exact hK.of_iso ((homologyFunctor C n).mapIso e.symm ≪≫ (homologyFunctorFactors C n).app K)
  have : Y.IsGE 1 := (isGE_iff Y 1).2 (fun i _ => key i)
  have : Y.IsLE 0 := (isLE_iff Y 0).2 (fun i _ => key i)
  exact TStructure.t.isZero Y 0 1

/-- The short complex of abelian groups: the integers, multiplication by 2, then reduction
mod 2. -/
noncomputable def S : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (2 • AddMonoidHom.id ℤ))
    (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))) (by
      ext
      simp
      decide)

/-- The short complex `S` is short exact. -/
lemma S_shortExact : S.ShortExact := by
  have h1 : Mono S.f := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro (a : ℤ) (b : ℤ) hab
    have hab' : (2 • AddMonoidHom.id ℤ) a = (2 • AddMonoidHom.id ℤ) b := hab
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, nsmul_eq_mul] at hab'
    show a = b
    push_cast at hab'
    lia
  have h2 : Epi S.g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro (y : ZMod 2)
    obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
    exact ⟨x, hx⟩
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.ab_exact_iff]
  intro (x : ℤ) hx
  have hx' : ((x : ℤ) : ZMod 2) = 0 := hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
  obtain ⟨k, rfl⟩ := hx'
  refine ⟨k, ?_⟩
  show (2 • AddMonoidHom.id ℤ) k = ((2 : ℕ) : ℤ) * k
  simp

/-- Reduction mod 2 from the integers has no section. -/
lemma S_no_section (s : S.X₃ ⟶ S.X₂) : s ≫ S.g ≠ 𝟙 _ := by
  intro h
  let σ : ZMod 2 →+ ℤ := s.hom
  have h1 : ((σ 1 : ℤ) : ZMod 2) = 1 :=
    congrArg (fun t : S.X₃ ⟶ S.X₃ => t.hom (1 : ZMod 2)) h
  have h2 : σ 1 + σ 1 = 0 := by
    rw [← map_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, map_zero]
  have h3 : σ 1 = 0 := by lia
  rw [h3] at h1
  simp at h1

/-- The group of rationals mod 1 is a cogenerator of the category of abelian groups. -/
lemma circle_cogen (A : AddCommGrpCat.{0})
    (h : ∀ g : A ⟶ AddCommGrpCat.of (AddCircle (1 : ℚ)), g = 0) : IsZero A := by
  have : Subsingleton A := by
    refine ⟨fun a b => ?_⟩
    by_contra hab
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (sub_ne_zero.2 hab)
    apply hc
    have := h (AddCommGrpCat.ofHom c)
    exact congrArg (fun t : A ⟶ AddCommGrpCat.of (AddCircle (1 : ℚ)) => t.hom (a - b)) this
  exact AddCommGrpCat.isZero_of_subsingleton A

end OMA.P_mo_417227

open OMA.P_mo_417227 in
theorem OMA.solution : type_of% @OMA.S_mo_417227.main := by
  intro H
  let _ : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _
  have := H (DerivedCategory AddCommGrpCat.{0})
    ((singleFunctor AddCommGrpCat.{0} 0).obj (AddCommGrpCat.of (AddCircle (1 : ℚ))))
    (fun Y hY => cogen circle_cogen Y hY) _ _ S_shortExact.singleδ
    (fun i g => ghost S_shortExact i g)
  exact delta_ne_zero S_shortExact S_no_section this
