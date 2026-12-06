import OMAStatements.S_mo_282136

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonoidalClosed
open OMA.S_mo_282136

namespace OMA.Conservative282136

universe u v w t i

section Generators

variable {C : Type u} [Category.{v} C]

private theorem bijective_on_retract {X Y P Q : C} (f : X ⟶ Y)
    (ι : P ⟶ Q) (p : Q ⟶ P) (hp : ι ≫ p = 𝟙 P)
    (hf : Function.Bijective (fun g : Q ⟶ X ↦ g ≫ f)) :
    Function.Bijective (fun g : P ⟶ X ↦ g ≫ f) := by
  constructor
  · intro a b hab
    have hh : (p ≫ a) ≫ f = (p ≫ b) ≫ f := by simpa only [Category.assoc] using congrArg (p ≫ ·) hab
    have hh' := congrArg (ι ≫ ·) (hf.injective hh)
    simpa only [← Category.assoc, hp, Category.id_comp] using hh'
  · intro a
    obtain ⟨b, hb⟩ := hf.surjective (p ≫ a)
    refine ⟨ι ≫ b, ?_⟩
    change (ι ≫ b) ≫ f = a
    change b ≫ f = p ≫ a at hb
    rw [Category.assoc, hb, ← Category.assoc, hp, Category.id_comp]

theorem coproduct_detects {ι : Type i} [HasZeroMorphisms C]
    (G : ι → C) [HasCoproduct G] (hG : DetectsIsomorphisms G)
    {X Y : C} (f : X ⟶ Y) (h : Function.Bijective (fun g : (∐ G) ⟶ X ↦ g ≫ f)) :
    IsIso f := by
  classical
  apply hG f
  intro j
  let p : (∐ G) ⟶ G j := Sigma.desc (fun k ↦ if e : k = j then eqToHom (congrArg G e) else 0)
  apply bijective_on_retract f (Sigma.ι G j) p _ h
  simp [p]

end Generators

section Enrichment

variable (V : Type w) [Category.{t} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory V C]

open MonoidalClosed in
noncomputable def representable (G : C) : EnrichedFunctor V C V where
  obj X := G ⟶[V] X
  map X Y := curry (eComp V G X Y)
  map_id X := by
    change eId V X ≫ curry (eComp V G X X) = MonoidalClosed.id _
    rw [MonoidalClosed.id_eq]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
    rw [← cancel_epi (ρ_ (G ⟶[V] X)).inv]
    simp
  map_comp X Y Z := by
    change eComp V X Y Z ≫ curry (eComp V G X Z) =
      (curry (eComp V G X Y) ⊗ₘ curry (eComp V G Y Z)) ≫ MonoidalClosed.comp _ _ _
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry, comp_eq, compTranspose_eq]
    conv_rhs => rw [← id_tensorHom]
    rw [associator_inv_naturality_assoc, tensorHom_def_assoc, id_tensorHom]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc]
    simp [e_assoc']

open MonoidalClosed in
private theorem ordinary_map (G : C) {X Y : C} (f : X ⟶ Y) :
    (eHomEquiv V (C := V)).symm (eHomEquiv V f ≫ (representable V G).map X Y) =
      eHomWhiskerLeft V G f := by
  change MonoidalClosed.uncurry' (eHomEquiv V f ≫ curry (eComp V G X Y)) = _
  rw [MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry]
  simp [eHomWhiskerLeft]

omit [MonoidalClosed V] in
private theorem postcomp_bijective_of_isIso (G : C) {X Y : C} (f : X ⟶ Y)
    [IsIso (eHomWhiskerLeft V G f)] : Function.Bijective (fun g : G ⟶ X ↦ g ≫ f) := by
  let k := eHomWhiskerLeft V G f
  have hk (g : G ⟶ X) : eHomEquiv V (g ≫ f) = eHomEquiv V g ≫ k := by
    change _ = eHomEquiv V g ≫ ((ρ_ _).inv ≫ _ ◁ eHomEquiv V f ≫ eComp V G X Y)
    rw [eHomEquiv_comp, tensorHom_def_assoc, rightUnitor_inv_naturality_assoc]
    simp [unitors_inv_equal]
  constructor
  · intro a b hab
    change a ≫ f = b ≫ f at hab
    apply (eHomEquiv V).injective
    apply (cancel_mono k).1
    rw [← hk, ← hk, hab]
  · intro a
    refine ⟨(eHomEquiv V).symm (eHomEquiv V a ≫ inv k), ?_⟩
    apply (eHomEquiv V).injective
    rw [hk, Equiv.apply_symm_apply]
    simp

theorem enriched_conservative {ι : Type i} [HasZeroMorphisms C]
    (G : ι → C) [HasCoproduct G] (hG : DetectsIsomorphisms G) :
    ∃ F : EnrichedFunctor V C V, F.forget.ReflectsIsomorphisms := by
  refine ⟨representable V (∐ G), ⟨?_⟩⟩
  intro X Y f hf
  let g := (ForgetEnrichment.equiv V (D := C)).functor.map f
  have hi : IsIso (eHomWhiskerLeft V (∐ G) g) := by
    rw [← ordinary_map V (∐ G) g]
    change IsIso ((eHomEquiv V (C := V)).symm
      (eHomEquiv V g ≫ (representable V (∐ G)).map _ _))
    have hg : eHomEquiv V g = ForgetEnrichment.homTo V f := Equiv.apply_symm_apply _ _
    rw [hg]
    exact Functor.map_isIso (ForgetEnrichment.equiv V (D := V)).functor
      ((representable V (∐ G)).forget.map f)
  have : IsIso g := coproduct_detects G hG g (postcomp_bijective_of_isIso V (∐ G) g)
  exact isIso_of_reflects_iso f (ForgetEnrichment.equiv V (D := C)).functor

end Enrichment

end OMA.Conservative282136


theorem OMA.solution : type_of% @OMA.S_mo_282136.main := by
  intro V₀ _ _ _ M₀ _ _ _ V _ _ _ M _ _ _ LV _ LM _ ι G _ hG
  exact OMA.Conservative282136.enriched_conservative V G hG
