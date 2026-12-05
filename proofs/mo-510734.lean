import OMAStatements.S_mo_510734

/-!
# Proof for MathOverflow 510734

Proves `OMA.S_mo_510734.main`: for small categories `C, D` and `F : C ⥤ D`, the unit of
`Lan_F ⊣ F^*` on `Type u` is pointwise monic (`HasMonicUnit F`) strictly between `F.Full ∧ F.Faithful`
and `F.Faithful`:
1. If `F` is full and faithful, `F.lanUnit` is a natural isomorphism (`IsIso`), hence pointwise monic.
2. If `HasMonicUnit F`, evaluating `F.lanUnit.app (coyoneda.obj (op c₁))` and using naturality
   at `𝟙 c₁` proves `F.Faithful`.
3. `Discrete Bool ⥤ Bool` (inclusion of the discrete 2-object category into the 2-element poset
   `false ≤ true`) satisfies `HasMonicUnit` (witnessed by extending any `X` along `Sum.inl` /
   `Sum.inr`) while failing `F.Full`.
4. `Bool ⥤ IndiscreteBool` (embedding the 2-element poset `false ≤ true` into the indiscrete
   2-object groupoid) is faithful, yet fails `HasMonicUnit` on `X(false) = Bool`, `X(true) = PUnit`.
-/

namespace OMA.P_mo_510734

open CategoryTheory
open OMA.S_mo_510734

universe u

private lemma fullFaithful_hasMonicUnit {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (hFull : F.Full) (hFaith : F.Faithful) : HasMonicUnit F := by
  let := hFull
  let := hFaith
  intro X c
  infer_instance

private lemma hasMonicUnit_faithful {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (h : HasMonicUnit F) : F.Faithful := by
  refine ⟨fun {c₁ c₂} {u v} huv => ?_⟩
  let X : C ⥤ Type u := coyoneda.obj (Opposite.op c₁)
  have hmono : Mono ((F.lanUnit.app X).app c₂) := h X c₂
  have nat_u := types_congr_hom ((F.lanUnit.app X).naturality u) (𝟙 c₁)
  have nat_v := types_congr_hom ((F.lanUnit.app X).naturality v) (𝟙 c₁)
  dsimp [X] at nat_u nat_v
  simp only [Category.id_comp] at nat_u nat_v
  have heq : ((F.lanUnit.app X).app c₂) u = ((F.lanUnit.app X).app c₂) v := by
    rw [nat_u, nat_v, huv]
  exact (mono_iff_injective ((F.lanUnit.app X).app c₂)).mp hmono heq

private def inclDiscBool : Discrete Bool ⥤ Bool where
  obj b := b.as
  map f := eqToHom (Discrete.eq_of_hom f ▸ rfl)
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

private def extObj (X : Discrete Bool ⥤ Type) : Bool → Type
  | false => X.obj ⟨false⟩
  | true => X.obj ⟨false⟩ ⊕ X.obj ⟨true⟩

private def extMap (X : Discrete Bool ⥤ Type) :
    ∀ {a b : Bool}, (a ⟶ b) → (extObj X a ⟶ extObj X b)
  | false, false, _ => 𝟙 _
  | false, true, _ => TypeCat.ofHom Sum.inl
  | true, true, _ => 𝟙 _
  | true, false, f => False.elim (absurd (leOfHom f) (by decide))

private def extFunctor (X : Discrete Bool ⥤ Type) : Bool ⥤ Type where
  obj := extObj X
  map := extMap X
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c <;>
      first
        | rfl
        | exact False.elim (absurd (leOfHom f) (by decide))
        | exact False.elim (absurd (leOfHom g) (by decide))

private def extUnitApp (X : Discrete Bool ⥤ Type) (c : Discrete Bool) :
    X.obj c ⟶ (inclDiscBool ⋙ extFunctor X).obj c :=
  match c with
  | ⟨false⟩ => 𝟙 _
  | ⟨true⟩ => TypeCat.ofHom Sum.inr

private def extUnit (X : Discrete Bool ⥤ Type) : X ⟶ inclDiscBool ⋙ extFunctor X where
  app := extUnitApp X
  naturality {a b} f := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · rw [Subsingleton.elim f (𝟙 _)]
      simp [extUnitApp, inclDiscBool, extFunctor, extObj]
    · exact False.elim ((by decide : false ≠ true) (Discrete.eq_of_hom f))
    · exact False.elim ((by decide : true ≠ false) (Discrete.eq_of_hom f))
    · rw [Subsingleton.elim f (𝟙 _)]
      simp [extUnitApp, inclDiscBool, extFunctor, extObj]

private lemma inclDiscBool_hasMonicUnit : HasMonicUnit inclDiscBool := by
  intro X c
  have hfac := Functor.descOfIsLeftKanExtension_fac_app
    (inclDiscBool.lan.obj X) (inclDiscBool.lanUnit.app X) (extFunctor X) (extUnit X) c
  have hmono : Mono ((extUnit X).app c) := by
    rcases c with ⟨b⟩
    cases b
    · rw [show (extUnit X).app ⟨false⟩ = TypeCat.ofHom id from rfl]
      exact (ofHom_mono_iff_injective id).mpr Function.injective_id
    · dsimp [extUnit, extUnitApp]
      exact (ofHom_mono_iff_injective Sum.inr).mpr Sum.inr_injective
  exact mono_of_mono_fac hfac

private lemma inclDiscBool_not_full : ¬ inclDiscBool.Full := by
  intro hFull
  let := hFull
  let f : inclDiscBool.obj ⟨false⟩ ⟶ inclDiscBool.obj ⟨true⟩ := homOfLE (Bool.false_le true)
  obtain ⟨g, _⟩ := inclDiscBool.map_surjective f
  have h := Discrete.ext (Discrete.eq_of_hom g)
  cases h

private structure IndiscreteBool where
  val : Bool

private instance : SmallCategory IndiscreteBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def toIndiscrete : Bool ⥤ IndiscreteBool where
  obj b := ⟨b⟩
  map _ := PUnit.unit

private lemma toIndiscrete_faithful : toIndiscrete.Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

private def boolPUnitObj : Bool → Type
  | false => Bool
  | true => PUnit

private def boolPUnitMap : ∀ {a b : Bool}, (a ⟶ b) → (boolPUnitObj a ⟶ boolPUnitObj b)
  | false, false, _ => 𝟙 Bool
  | false, true, _ => TypeCat.ofHom (fun _ => PUnit.unit)
  | true, true, _ => 𝟙 PUnit
  | true, false, f => False.elim (absurd (leOfHom f) (by decide))

private def boolPUnitFunctor : Bool ⥤ Type where
  obj := boolPUnitObj
  map := boolPUnitMap
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c <;>
      first
        | rfl
        | exact False.elim (absurd (leOfHom f) (by decide))
        | exact False.elim (absurd (leOfHom g) (by decide))

private lemma toIndiscrete_not_hasMonicUnit : ¬ HasMonicUnit toIndiscrete := by
  intro h
  have hmono : Mono ((toIndiscrete.lanUnit.app boolPUnitFunctor).app false) :=
    h boolPUnitFunctor false
  let g : (false : Bool) ⟶ true := homOfLE (Bool.false_le true)
  let f : toIndiscrete.obj true ⟶ toIndiscrete.obj false := PUnit.unit
  have hgf : toIndiscrete.map g ≫ f = 𝟙 (toIndiscrete.obj false) := rfl
  let ptTrue : PUnit ⟶ boolPUnitFunctor.obj false := TypeCat.ofHom (fun _ => true)
  let ptFalse : PUnit ⟶ boolPUnitFunctor.obj false := TypeCat.ofHom (fun _ => false)
  have eq_const : ptTrue ≫ boolPUnitFunctor.map g = ptFalse ≫ boolPUnitFunctor.map g := by
    ext; rfl
  have step (pt : PUnit ⟶ boolPUnitFunctor.obj false) :
      pt ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app false =
        pt ≫ boolPUnitFunctor.map g ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app true ≫
          (toIndiscrete.lan.obj boolPUnitFunctor).map f := by
    have hnat :
        boolPUnitFunctor.map g ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app true =
          (toIndiscrete.lanUnit.app boolPUnitFunctor).app false ≫
            (toIndiscrete.lan.obj boolPUnitFunctor).map (toIndiscrete.map g) :=
      (toIndiscrete.lanUnit.app boolPUnitFunctor).naturality g
    calc
      pt ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app false
          = pt ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app false ≫
              (toIndiscrete.lan.obj boolPUnitFunctor).map (𝟙 (toIndiscrete.obj false)) := by
            rw [CategoryTheory.Functor.map_id]; ext; rfl
      _ = pt ≫ ((toIndiscrete.lanUnit.app boolPUnitFunctor).app false ≫
              (toIndiscrete.lan.obj boolPUnitFunctor).map (toIndiscrete.map g)) ≫
            (toIndiscrete.lan.obj boolPUnitFunctor).map f := by
            rw [← hgf, CategoryTheory.Functor.map_comp]
            simp only [Category.assoc]
      _ = pt ≫ (boolPUnitFunctor.map g ≫
              (toIndiscrete.lanUnit.app boolPUnitFunctor).app true) ≫
            (toIndiscrete.lan.obj boolPUnitFunctor).map f := by
            rw [← hnat]
      _ = pt ≫ boolPUnitFunctor.map g ≫
            (toIndiscrete.lanUnit.app boolPUnitFunctor).app true ≫
            (toIndiscrete.lan.obj boolPUnitFunctor).map f := by
            simp only [Category.assoc]
  have h1 :
      ptTrue ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app false =
        ptFalse ≫ (toIndiscrete.lanUnit.app boolPUnitFunctor).app false := by
    rw [step ptTrue, step ptFalse]
    simp only [← Category.assoc, eq_const]
  have h2 : ptTrue = ptFalse := (cancel_mono _).mp h1
  have htf : true = false := types_congr_hom h2 PUnit.unit
  exact (by decide : true ≠ false) htf

end OMA.P_mo_510734

/-- Proves `OMA.S_mo_510734.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ F
    exact ⟨fun ⟨h1, h2⟩ => OMA.P_mo_510734.fullFaithful_hasMonicUnit F h1 h2,
      OMA.P_mo_510734.hasMonicUnit_faithful F⟩
  · exact ⟨CategoryTheory.Discrete Bool, Bool, inferInstance, inferInstance,
      OMA.P_mo_510734.inclDiscBool,
      OMA.P_mo_510734.inclDiscBool_hasMonicUnit,
      OMA.P_mo_510734.inclDiscBool_not_full⟩
  · exact ⟨Bool, OMA.P_mo_510734.IndiscreteBool, inferInstance, inferInstance,
      OMA.P_mo_510734.toIndiscrete,
      OMA.P_mo_510734.toIndiscrete_faithful,
      OMA.P_mo_510734.toIndiscrete_not_hasMonicUnit⟩
