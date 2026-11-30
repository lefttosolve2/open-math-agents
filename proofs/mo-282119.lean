import OMAStatements.S_mo_282119
import Mathlib

/-!
# Proof of mo-282119: Internal sets in a category

Source: https://mathoverflow.net/questions/282119
Statement PR #91962 by @Aryan-Poonacha.
KNOWN: Todd Trimble, https://mathoverflow.net/questions/282119

Proof outline:
Show that evaluation at the singleton finite type `one = FintypeCat.of PUnit` defines an
equivalence of categories from the full subcategory of finite-limit-preserving functors
`FintypeCat.{0}ᵒᵖ ⥤ C` to `C`:
1. Every object `op X` in `FintypeCat.{0}ᵒᵖ` is the categorical product of `X`-many copies
   of `op one`, so any finite-limit-preserving functor `G` sends `op X` to the `X`-fold product
   of `G.obj (op one)`. This makes evaluation `eval C` at `op one` faithful and full.
2. For each `c : C`, the power functor `X ↦ ∏ᶜ (fun _ : X.unop => c)` satisfies
   `powerFunctor c ⋙ coyoneda.obj (op d) ≅ (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op ⋙ yoneda.obj (d ⟶ c)`
   for every `d : C`. Since `FintypeCat.incl` and `uliftFunctor` preserve finite colimits and
   `yoneda.obj` preserves limits, `powerFunctor c` preserves finite limits via joint reflection
   of limits by `coyoneda`, giving essential surjectivity of `eval C`.
-/

namespace OMA.P_mo_282119

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

abbrev one : FintypeCat.{0} := FintypeCat.of PUnit

def opProj {X : FintypeCat.{0}} (x : X) : op X ⟶ op one :=
  (FintypeCat.homMk (fun _ : PUnit => x)).op

def opFan (X : FintypeCat.{0}) : Fan (fun _ : X => op one) :=
  Fan.mk (op X) opProj

lemma comp_opProj {X Y : FintypeCat.{0}ᵒᵖ} (u : X ⟶ Y) (y : Y.unop) :
    u ≫ opProj y = opProj (u.unop y) := by
  apply Quiver.Hom.unop_inj
  ext _
  rfl

lemma opProj_one (u : one) : opProj u = 𝟙 (op one) := by
  apply Quiver.Hom.unop_inj
  ext v

def opFanIsLimit (X : FintypeCat.{0}) : IsLimit (opFan X) :=
  Fan.IsLimit.mk (opFan X)
    (fun s => (FintypeCat.homMk (fun x : X => (s.proj x).unop PUnit.unit)).op)
    (fun s j => by
      apply Quiver.Hom.unop_inj
      ext u
      cases u
      simp [opFan, opProj]
      rfl)
    (fun s m hm => by
      apply Quiver.Hom.unop_inj
      ext x
      have h := congrArg Quiver.Hom.unop (hm x)
      exact ConcreteCategory.congr_hom h PUnit.unit)

noncomputable def mapOpFanIsLimit {C : Type u} [Category.{v} C]
    (F : FintypeCat.{0}ᵒᵖ ⥤ C) [PreservesFiniteLimits F] (X : FintypeCat.{0}) :
    IsLimit (Fan.mk (F.obj (op X)) (fun x : X => F.map (opProj x))) :=
  isLimitFanMkObjOfIsLimit F (fun _ : X => op one) opProj (opFanIsLimit X)

abbrev lexProp (C : Type u) [Category.{v} C] : ObjectProperty (FintypeCat.{0}ᵒᵖ ⥤ C) :=
  fun F => PreservesFiniteLimits F

def eval (C : Type u) [Category.{v} C] : (lexProp C).FullSubcategory ⥤ C where
  obj F := F.obj.obj (op one)
  map f := f.hom.app (op one)

lemma eval_faithful (C : Type u) [Category.{v} C] : (eval C).Faithful := by
  refine { map_injective := ?_ }
  intro F G f g h
  apply ObjectProperty.hom_ext
  ext X
  cases X with | op X =>
  have := G.property
  refine Fan.IsLimit.hom_ext (mapOpFanIsLimit G.obj X) _ _ fun x => ?_
  simp only [Fan.mk_pt, fan_mk_proj]
  rw [← f.hom.naturality (opProj x), ← g.hom.naturality (opProj x)]
  congr 1

lemma eval_full (C : Type u) [Category.{v} C] : (eval C).Full := by
  refine { map_surjective := ?_ }
  intro F G h
  dsimp [eval] at h
  have hfac : ∀ (Z : FintypeCat.{0}) (z : Z),
      have := G.property
      Fan.IsLimit.lift (mapOpFanIsLimit G.obj Z)
        (fun x : Z => F.obj.map (opProj x) ≫ h) ≫ G.obj.map (opProj z) =
      F.obj.map (opProj z) ≫ h := fun Z z => by
    have := G.property
    simpa [fan_mk_proj] using
      Fan.IsLimit.fac (mapOpFanIsLimit G.obj Z)
        (fun x : Z => F.obj.map (opProj x) ≫ h) z
  let α : F.obj ⟶ G.obj :=
    { app := fun X =>
        have := G.property
        Fan.IsLimit.lift (mapOpFanIsLimit G.obj X.unop)
          (fun x : X.unop => F.obj.map (opProj x) ≫ h)
      naturality := fun {X Y} u => by
        have := G.property
        refine Fan.IsLimit.hom_ext (mapOpFanIsLimit G.obj Y.unop) _ _ fun y => ?_
        simp only [Fan.mk_pt, fan_mk_proj, Category.assoc]
        rw [hfac Y.unop y, ← F.obj.map_comp_assoc, comp_opProj u y]
        rw [← G.obj.map_comp, comp_opProj u y, hfac X.unop (u.unop y)] }
  refine ⟨ObjectProperty.homMk α, ?_⟩
  have := G.property
  refine Fan.IsLimit.hom_ext (mapOpFanIsLimit G.obj one) _ _ fun u => ?_
  simp only [eval, ObjectProperty.homMk_hom, Fan.mk_pt, fan_mk_proj]
  dsimp only [α]
  rw [hfac one u, opProj_one u, F.obj.map_id, G.obj.map_id, Category.id_comp, Category.comp_id]

noncomputable def powerFunctor {C : Type u} [Category.{v} C] [HasFiniteLimits C] (c : C) :
    FintypeCat.{0}ᵒᵖ ⥤ C where
  obj X := ∏ᶜ (fun _ : X.unop => c)
  map {X Y} u := Pi.lift (fun y : Y.unop => Pi.π (fun _ : X.unop => c) (u.unop y))
  map_id X := by
    ext x
    simp
  map_comp u v := by
    ext z
    simp

noncomputable def powerCoyonedaIso {C : Type u} [Category.{v} C] [HasFiniteLimits C] (c d : C) :
    (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op ⋙ yoneda.obj (d ⟶ c) ≅
      powerFunctor c ⋙ coyoneda.obj (op d) :=
  NatIso.ofComponents
    (fun X =>
      { hom := TypeCat.ofHom (fun φ : ULift.{v} X.unop.obj ⟶ (d ⟶ c) =>
          Pi.lift (fun x : X.unop => φ (ULift.up x)))
        inv := TypeCat.ofHom (fun ψ : d ⟶ ∏ᶜ (fun _ : X.unop => c) =>
          TypeCat.ofHom (fun x : ULift.{v} X.unop.obj => ψ ≫ Pi.π (fun _ : X.unop => c) x.down))
        hom_inv_id := by
          ext φ
          dsimp [yoneda, uliftFunctor, FintypeCat.incl] at φ ⊢
          ext ⟨x⟩
          exact Pi.lift_π _ x
        inv_hom_id := by
          ext ψ
          apply Pi.hom_ext
          intro x
          exact Pi.lift_π _ x })
    (fun {X Y} u => by
      dsimp [powerFunctor, uliftFunctor, FintypeCat.incl]
      ext φ y
      erw [Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl)

lemma powerFunctor_preservesFiniteLimits {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (c : C) : PreservesFiniteLimits (powerFunctor c) := by
  have hpres : ∀ d : C, PreservesFiniteLimits (powerFunctor c ⋙ coyoneda.obj (op d)) := by
    intro d
    have : PreservesFiniteColimits FintypeCat.incl.{0} :=
      FintypeCat.inclusion_preservesFiniteColimits
    have : PreservesFiniteColimits uliftFunctor.{v, 0} :=
      PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} uliftFunctor.{v, 0}
    have : PreservesFiniteColimits (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}) :=
      comp_preservesFiniteColimits _ _
    have : PreservesFiniteLimits (FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op :=
      preservesFiniteLimits_op _
    have : PreservesFiniteLimits (yoneda.obj (d ⟶ c)) :=
      PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _
    have : PreservesFiniteLimits
        ((FintypeCat.incl.{0} ⋙ uliftFunctor.{v, 0}).op ⋙ yoneda.obj (d ⟶ c)) :=
      comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso (powerCoyonedaIso c d)
  exact
    { preservesFiniteLimits := fun J _ _ =>
        { preservesLimit := fun {K} =>
            { preserves := fun {t} ht => by
                refine ⟨(Cone.isLimitCoyonedaEquiv ((powerFunctor c).mapCone t)).symm fun d => ?_⟩
                cases d with | op d =>
                have := hpres d
                exact IsLimit.ofIsoLimit
                  (isLimitOfPreserves (powerFunctor c ⋙ coyoneda.obj (op d)) ht)
                  (Functor.mapConeMapCone t).symm } } }

lemma eval_essSurj (C : Type u) [Category.{v} C] [HasFiniteLimits C] : (eval C).EssSurj := by
  refine Functor.EssSurj.mk fun c => ?_
  refine ⟨⟨powerFunctor c, powerFunctor_preservesFiniteLimits c⟩, ⟨?_⟩⟩
  exact
    { hom := Pi.π (fun _ : PUnit => c) PUnit.unit
      inv := Pi.lift (fun _ : PUnit => 𝟙 c)
      hom_inv_id := by
        dsimp [eval, powerFunctor]
        apply Pi.hom_ext
        intro ⟨⟩
        simp
      inv_hom_id := Pi.lift_π _ PUnit.unit }

end OMA.P_mo_282119

theorem OMA.solution : type_of% @OMA.S_mo_282119.main := by
  intro C _ _
  have : (OMA.P_mo_282119.eval C).Faithful := OMA.P_mo_282119.eval_faithful C
  have : (OMA.P_mo_282119.eval C).Full := OMA.P_mo_282119.eval_full C
  have : (OMA.P_mo_282119.eval C).EssSurj := OMA.P_mo_282119.eval_essSurj C
  have : (OMA.P_mo_282119.eval C).IsEquivalence := {}
  exact ⟨(OMA.P_mo_282119.eval C).asEquivalence⟩
