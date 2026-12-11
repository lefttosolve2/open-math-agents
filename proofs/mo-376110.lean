import OMAStatements.S_mo_376110
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Disproof of MathOverflow 376110

In any model category, fibrant objects are closed under retracts (since fibrations are closed
under retracts and the terminal map of a retract object is a retract arrow of the terminal map).
Over the walking arrow category `C = Fin 2` (`0 ⟶ 1`), we construct a 2-object category `D` over
`C` (with a non-identity idempotent `idem` on `d0` over `0` and a single morphism `u : d0 ⟶ d1`
over `0 ⟶ 1` satisfying `idem ≫ u = u`) that is not fibered over `C`, together with a 3-object
fibered category `E` over `C` (adjoining `e0` over `0` with unique `p : d0 ⟶ e0` and strongly
Cartesian `lift : e0 ⟶ d1` factoring `u`) of which `D` is a retract in `Over (Cat.of (Fin 2))`.
Hence no model structure on `Over (Cat.of (Fin 2))` has the fibered categories as its fibrant
objects.
-/

namespace Mo376110

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomotopicalAlgebra

private inductive DObj : Type
  | d0 : DObj
  | d1 : DObj
  deriving DecidableEq

private inductive DHom : DObj → DObj → Type
  | id0 : DHom .d0 .d0
  | idem : DHom .d0 .d0
  | u : DHom .d0 .d1
  | id1 : DHom .d1 .d1
  deriving DecidableEq

private def dComp : {X Y Z : DObj} → DHom X Y → DHom Y Z → DHom X Z
  | .d0, .d0, .d0, .id0, g => g
  | .d0, .d0, .d0, .idem, _ => .idem
  | .d0, .d0, .d1, _, .u => .u
  | .d0, .d1, .d1, .u, .id1 => .u
  | .d1, .d1, .d1, .id1, .id1 => .id1

private instance : SmallCategory DObj where
  Hom := DHom
  id
    | .d0 => .id0
    | .d1 => .id1
  comp := dComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def f01 : (0 : Fin 2) ⟶ (1 : Fin 2) :=
  homOfLE (by decide : (0 : Fin 2) ≤ 1)

private def dProj : DObj ⥤ Fin 2 where
  obj
    | .d0 => 0
    | .d1 => 1
  map {X Y} f :=
    match X, Y, f with
    | .d0, .d0, _ => 𝟙 (0 : Fin 2)
    | .d0, .d1, .u => f01
    | .d1, .d1, .id1 => 𝟙 (1 : Fin 2)
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> apply Subsingleton.elim

private inductive EObj : Type
  | d0 : EObj
  | e0 : EObj
  | d1 : EObj
  deriving DecidableEq

private inductive EHom : EObj → EObj → Type
  | id0 : EHom .d0 .d0
  | idem : EHom .d0 .d0
  | p : EHom .d0 .e0
  | u : EHom .d0 .d1
  | ide : EHom .e0 .e0
  | lift : EHom .e0 .d1
  | id1 : EHom .d1 .d1
  deriving DecidableEq

private def eComp : {X Y Z : EObj} → EHom X Y → EHom Y Z → EHom X Z
  | .d0, .d0, .d0, .id0, g => g
  | .d0, .d0, .d0, .idem, _ => .idem
  | .d0, .d0, .e0, _, .p => .p
  | .d0, .d0, .d1, _, .u => .u
  | .d0, .e0, .e0, .p, .ide => .p
  | .d0, .e0, .d1, .p, .lift => .u
  | .d0, .d1, .d1, .u, .id1 => .u
  | .e0, .e0, .e0, .ide, .ide => .ide
  | .e0, .e0, .d1, .ide, .lift => .lift
  | .e0, .d1, .d1, .lift, .id1 => .lift
  | .d1, .d1, .d1, .id1, .id1 => .id1

private instance : SmallCategory EObj where
  Hom := EHom
  id
    | .d0 => .id0
    | .e0 => .ide
    | .d1 => .id1
  comp := eComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def eProj : EObj ⥤ Fin 2 where
  obj
    | .d0 => 0
    | .e0 => 0
    | .d1 => 1
  map {X Y} f :=
    match X, Y, f with
    | .d0, .d0, _ => 𝟙 (0 : Fin 2)
    | .d0, .e0, .p => 𝟙 (0 : Fin 2)
    | .d0, .d1, .u => f01
    | .e0, .e0, .ide => 𝟙 (0 : Fin 2)
    | .e0, .d1, .lift => f01
    | .d1, .d1, .id1 => 𝟙 (1 : Fin 2)
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> apply Subsingleton.elim

private def incl : DObj ⥤ EObj where
  obj
    | .d0 => .d0
    | .d1 => .d1
  map
    | .id0 => .id0
    | .idem => .idem
    | .u => .u
    | .id1 => .id1
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

private def retr : EObj ⥤ DObj where
  obj
    | .d0 => .d0
    | .e0 => .d0
    | .d1 => .d1
  map
    | .id0 => .id0
    | .idem => .idem
    | .p => .idem
    | .u => .u
    | .ide => .id0
    | .lift => .u
    | .id1 => .id1
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

private theorem eProj_lift_stronglyCartesian :
    IsStronglyCartesian eProj f01 EHom.lift := by
  have hlift : IsHomLift eProj f01 EHom.lift :=
    IsHomLift.of_fac eProj f01 EHom.lift rfl rfl (Subsingleton.elim _ _)
  refine { toIsHomLift := hlift, universal_property' := fun {c} g φ' _ => ?_ }
  cases φ' with
  | u =>
    refine ⟨EHom.p, ⟨?_, rfl⟩, ?_⟩
    · have hg : g = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
      subst hg
      exact IsHomLift.of_fac eProj (𝟙 (0 : Fin 2)) EHom.p rfl rfl (Subsingleton.elim _ _)
    · rintro τ ⟨_, _⟩
      cases τ
      rfl
  | lift =>
    refine ⟨EHom.ide, ⟨?_, rfl⟩, ?_⟩
    · have hg : g = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
      subst hg
      exact IsHomLift.of_fac eProj (𝟙 (0 : Fin 2)) EHom.ide rfl rfl (Subsingleton.elim _ _)
    · rintro τ ⟨_, _⟩
      cases τ
      rfl
  | id1 =>
    exact absurd (leOfHom g) (by decide)

private theorem eProj_isFibered : eProj.IsFibered := by
  refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  have hid : ∀ x : EObj, IsStronglyCartesian eProj (𝟙 (eProj.obj x)) (𝟙 x) := fun x =>
    { toIsHomLift := inferInstance
      universal_property' := fun {c} g φ' hφ' =>
        ⟨φ', ⟨by simpa using hφ', Category.comp_id φ'⟩,
          fun τ ⟨_, hτ⟩ => by simpa using hτ⟩ }
  match R with
  | ⟨0, _⟩ =>
    cases a with
    | d0 => exact ⟨EObj.d0, 𝟙 EObj.d0, (Subsingleton.elim f (𝟙 (eProj.obj EObj.d0))) ▸ hid _⟩
    | e0 => exact ⟨EObj.e0, 𝟙 EObj.e0, (Subsingleton.elim f (𝟙 (eProj.obj EObj.e0))) ▸ hid _⟩
    | d1 => exact ⟨EObj.e0, EHom.lift, (Subsingleton.elim f f01) ▸ eProj_lift_stronglyCartesian⟩
  | ⟨1, _⟩ =>
    cases a with
    | d0 => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f))
    | e0 => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f))
    | d1 => exact ⟨EObj.d1, 𝟙 EObj.d1, (Subsingleton.elim f (𝟙 (eProj.obj EObj.d1))) ▸ hid _⟩

private theorem dProj_not_isFibered : ¬ dProj.IsFibered := by
  intro _
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian dProj (a := DObj.d1) rfl f01
  cases φ with
  | id1 =>
    have : IsHomLift dProj f01 DHom.id1 := hφ.toIsHomLift
    have h01 : (0 : Fin 2) = 1 := (IsHomLift.domain_eq dProj f01 DHom.id1).symm
    exact absurd h01 (by decide)
  | u =>
    have : IsCartesian dProj f01 DHom.u := hφ
    have : IsHomLift dProj f01 DHom.u := hφ.toIsHomLift
    have : IsHomLift dProj (𝟙 (0 : Fin 2)) DHom.id0 :=
      IsHomLift.of_fac dProj (𝟙 (0 : Fin 2)) DHom.id0 rfl rfl (Subsingleton.elim _ _)
    have : IsHomLift dProj (𝟙 (0 : Fin 2)) DHom.idem :=
      IsHomLift.of_fac dProj (𝟙 (0 : Fin 2)) DHom.idem rfl rfl (Subsingleton.elim _ _)
    have h1 : DHom.id0 = IsCartesian.map dProj f01 DHom.u DHom.u :=
      IsCartesian.map_uniq dProj f01 DHom.u DHom.u DHom.id0 rfl
    have h2 : DHom.idem = IsCartesian.map dProj f01 DHom.u DHom.u :=
      IsCartesian.map_uniq dProj f01 DHom.u DHom.u DHom.idem rfl
    exact absurd (h1.trans h2.symm) (by decide)

private theorem incl_comp_eProj : incl ⋙ eProj = dProj :=
  CategoryTheory.Functor.ext (by intro X; cases X <;> rfl)
    (by intro X Y f; cases f <;> apply Subsingleton.elim)

private theorem retr_comp_dProj : retr ⋙ dProj = eProj :=
  CategoryTheory.Functor.ext (by intro X; cases X <;> rfl)
    (by intro X Y f; cases f <;> apply Subsingleton.elim)

private theorem incl_comp_retr : incl ⋙ retr = 𝟭 DObj :=
  CategoryTheory.Functor.ext (by intro X; cases X <;> rfl)
    (by intro X Y f; cases f <;> rfl)

private def objD : Over (Cat.of (Fin 2)) := Over.mk dProj.toCatHom
private def objE : Over (Cat.of (Fin 2)) := Over.mk eProj.toCatHom

private def overIncl : objD ⟶ objE :=
  Over.homMk incl.toCatHom (Cat.Hom.ext incl_comp_eProj)

private def overRetr : objE ⟶ objD :=
  Over.homMk retr.toCatHom (Cat.Hom.ext retr_comp_dProj)

private theorem overIncl_overRetr : overIncl ≫ overRetr = 𝟙 objD := by
  apply Over.OverMorphism.ext
  exact Cat.Hom.ext incl_comp_retr

theorem mainDisproof :
    ¬ (∀ (C : Type) [SmallCategory C],
        ∃ inst : ModelCategory (Over (Cat.of C)),
          letI := inst
          ∀ X : Over (Cat.of C), IsFibrant X ↔ X.hom.toFunctor.IsFibered) := by
  intro h
  obtain ⟨inst, hiff⟩ := h (Fin 2)
  let _ := inst
  have hE : IsFibrant objE := (hiff objE).mpr eProj_isFibered
  have hret : RetractArrow (terminal.from objD) (terminal.from objE) :=
    { i := Arrow.homMk overIncl (𝟙 _) (by simp)
      r := Arrow.homMk overRetr (𝟙 _) (by simp)
      retract := by ext <;> simp [overIncl_overRetr] }
  have hD : IsFibrant objD := by
    rw [isFibrant_iff, fibration_iff] at hE ⊢
    exact MorphismProperty.of_retract hret hE
  exact dProj_not_isFibered ((hiff objD).mp hD)

end Mo376110

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) :=
  Mo376110.mainDisproof
