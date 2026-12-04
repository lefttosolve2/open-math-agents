import OMAStatements.S_mo_489579
import Mathlib

open CategoryTheory
open OMA.S_mo_489579

private lemma softenedMap_spec {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C)
    {X Y : C} (f : X ⟶ Y) :
    softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
    softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
  Classical.choose_spec
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

private lemma softenedUnit_fac_eq {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    softenedUnitApp M F X ≫ softenedRightApp M F X = M.η.app X :=
  (unitFac M F X).fac

private lemma retraction_comp_right {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    M.η.app (softenedObj M F X) ≫ (M.map (softenedRightApp M F X) ≫ M.μ.app X) =
      softenedRightApp M F X := by
  rw [← Category.assoc, ← M.η.naturality (softenedRightApp M F X),
    Category.assoc, M.left_unit, Category.comp_id]
  rfl

private lemma retraction_comp_map_unit {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C) :
    M.map (softenedUnitApp M F X) ≫ (M.map (softenedRightApp M F X) ≫ M.μ.app X) =
      𝟙 (M.obj X) := by
  rw [← Category.assoc, ← M.map_comp, softenedUnit_fac_eq, M.right_unit]
  rfl

private lemma map_unit_eq_unit_of_iso_unit {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C)
    [IsIso (softenedUnitApp M F (softenedObj M F X))] :
    softenedMap M F (softenedUnitApp M F X) = softenedUnitApp M F (softenedObj M F X) := by
  set e : softenedObj M F X ⟶ softenedObj M F X :=
    softenedMap M F (softenedUnitApp M F X) ≫ inv (softenedUnitApp M F (softenedObj M F X))
  have hspec := softenedMap_spec M F (softenedUnitApp M F X)
  have huniq := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X)
    (unitFac M F X).hi (unitFac M F X).hp
    (softenedUnitApp M F X) (softenedRightApp M F X) rfl
  have he : softenedUnitApp M F X ≫ e = softenedUnitApp M F X ∧
      e ≫ softenedRightApp M F X = softenedRightApp M F X := by
    constructor
    · calc
        softenedUnitApp M F X ≫ e
            = (softenedUnitApp M F X ≫ softenedMap M F (softenedUnitApp M F X)) ≫
                inv (softenedUnitApp M F (softenedObj M F X)) := by
              rw [Category.assoc]
        _ = (softenedUnitApp M F X ≫ softenedUnitApp M F (softenedObj M F X)) ≫
              inv (softenedUnitApp M F (softenedObj M F X)) := by
              rw [hspec.1]
        _ = softenedUnitApp M F X := by simp
    · let rtil := M.map (softenedRightApp M F X) ≫ M.μ.app X
      calc
        e ≫ softenedRightApp M F X
            = e ≫ (M.η.app (softenedObj M F X) ≫ rtil) := by
              rw [retraction_comp_right]
        _ = e ≫ ((softenedUnitApp M F (softenedObj M F X) ≫
              softenedRightApp M F (softenedObj M F X)) ≫ rtil) := by
              rw [softenedUnit_fac_eq]
        _ = (softenedMap M F (softenedUnitApp M F X) ≫
              inv (softenedUnitApp M F (softenedObj M F X)) ≫
              softenedUnitApp M F (softenedObj M F X)) ≫
              (softenedRightApp M F (softenedObj M F X) ≫ rtil) := by
              simp only [e, Category.assoc]
        _ = (softenedMap M F (softenedUnitApp M F X) ≫
              softenedRightApp M F (softenedObj M F X)) ≫ rtil := by
              simp [Category.assoc]
        _ = (softenedRightApp M F X ≫ M.map (softenedUnitApp M F X)) ≫ rtil := by
              rw [hspec.2]
        _ = softenedRightApp M F X ≫ (M.map (softenedUnitApp M F X) ≫ rtil) := by
              rw [Category.assoc]
        _ = softenedRightApp M F X := by
              rw [retraction_comp_map_unit, Category.comp_id]
  have hid : softenedUnitApp M F X ≫ 𝟙 (softenedObj M F X) = softenedUnitApp M F X ∧
      𝟙 (softenedObj M F X) ≫ softenedRightApp M F X = softenedRightApp M F X := by
    simp
  have he_id : e = 𝟙 (softenedObj M F X) := huniq.unique he hid
  calc
    softenedMap M F (softenedUnitApp M F X)
        = (softenedMap M F (softenedUnitApp M F X) ≫
            inv (softenedUnitApp M F (softenedObj M F X))) ≫
            softenedUnitApp M F (softenedObj M F X) := by
          simp [Category.assoc]
    _ = e ≫ softenedUnitApp M F (softenedObj M F X) := rfl
    _ = softenedUnitApp M F (softenedObj M F X) := by rw [he_id, Category.id_comp]

private lemma map_unit_eq_unit_of_iso_map {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C) (X : C)
    [IsIso (softenedMap M F (softenedUnitApp M F X))] :
    softenedMap M F (softenedUnitApp M F X) = softenedUnitApp M F (softenedObj M F X) := by
  set e : softenedObj M F X ⟶ softenedObj M F X :=
    softenedUnitApp M F (softenedObj M F X) ≫ inv (softenedMap M F (softenedUnitApp M F X))
  have hspec := softenedMap_spec M F (softenedUnitApp M F X)
  have huniq := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X)
    (unitFac M F X).hi (unitFac M F X).hp
    (softenedUnitApp M F X) (softenedRightApp M F X) rfl
  have he : softenedUnitApp M F X ≫ e = softenedUnitApp M F X ∧
      e ≫ softenedRightApp M F X = softenedRightApp M F X := by
    constructor
    · calc
        softenedUnitApp M F X ≫ e
            = (softenedUnitApp M F X ≫ softenedUnitApp M F (softenedObj M F X)) ≫
                inv (softenedMap M F (softenedUnitApp M F X)) := by
              rw [Category.assoc]
        _ = (softenedUnitApp M F X ≫ softenedMap M F (softenedUnitApp M F X)) ≫
              inv (softenedMap M F (softenedUnitApp M F X)) := by
              rw [← hspec.1]
        _ = softenedUnitApp M F X := by simp
    · let rtil := M.map (softenedRightApp M F X) ≫ M.μ.app X
      calc
        e ≫ softenedRightApp M F X
            = e ≫ (softenedRightApp M F X ≫ (M.map (softenedUnitApp M F X) ≫ rtil)) := by
              rw [retraction_comp_map_unit, Category.comp_id]
        _ = e ≫ ((softenedRightApp M F X ≫ M.map (softenedUnitApp M F X)) ≫ rtil) := by
              simp only [Category.assoc]
        _ = e ≫ ((softenedMap M F (softenedUnitApp M F X) ≫
              softenedRightApp M F (softenedObj M F X)) ≫ rtil) := by
              rw [← hspec.2]
        _ = (softenedUnitApp M F (softenedObj M F X) ≫
              inv (softenedMap M F (softenedUnitApp M F X)) ≫
              softenedMap M F (softenedUnitApp M F X)) ≫
              (softenedRightApp M F (softenedObj M F X) ≫ rtil) := by
              simp only [e, Category.assoc]
        _ = (softenedUnitApp M F (softenedObj M F X) ≫
              softenedRightApp M F (softenedObj M F X)) ≫ rtil := by
              simp
        _ = M.η.app (softenedObj M F X) ≫ rtil := by
              rw [softenedUnit_fac_eq]
        _ = softenedRightApp M F X := retraction_comp_right M F X
  have hid : softenedUnitApp M F X ≫ 𝟙 (softenedObj M F X) = softenedUnitApp M F X ∧
      𝟙 (softenedObj M F X) ≫ softenedRightApp M F X = softenedRightApp M F X := by
    simp
  have he_id : e = 𝟙 (softenedObj M F X) := huniq.unique he hid
  symm
  calc
    softenedUnitApp M F (softenedObj M F X)
        = (softenedUnitApp M F (softenedObj M F X) ≫
            inv (softenedMap M F (softenedUnitApp M F X))) ≫
            softenedMap M F (softenedUnitApp M F X) := by
          simp
    _ = e ≫ softenedMap M F (softenedUnitApp M F X) := rfl
    _ = softenedMap M F (softenedUnitApp M F X) := by rw [he_id, Category.id_comp]

theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ hIso
  have hboth :
      (∀ X : C, IsIso ((softenedUnit M F).app ((softenedFunctor M F).obj X))) ∧
      (∀ X : C, (softenedFunctor M F).map ((softenedUnit M F).app X) =
        (softenedUnit M F).app ((softenedFunctor M F).obj X)) := by
    rcases hIso with hL | hR
    · refine ⟨hL, fun X => ?_⟩
      have : IsIso (softenedUnitApp M F (softenedObj M F X)) := hL X
      exact map_unit_eq_unit_of_iso_unit M F X
    · have heq : ∀ X : C, (softenedFunctor M F).map ((softenedUnit M F).app X) =
          (softenedUnit M F).app ((softenedFunctor M F).obj X) := fun X => by
        have : IsIso (softenedMap M F (softenedUnitApp M F X)) := hR X
        exact map_unit_eq_unit_of_iso_map M F X
      refine ⟨fun X => ?_, heq⟩
      rw [← heq X]
      exact hR X
  have : ∀ X : C, IsIso ((softenedUnit M F).app ((softenedFunctor M F).obj X)) := hboth.1
  let μF : softenedFunctor M F ⋙ softenedFunctor M F ⟶ softenedFunctor M F :=
    { app := fun X => inv ((softenedUnit M F).app ((softenedFunctor M F).obj X))
      naturality := fun {X Y} f => by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact ((softenedUnit M F).naturality ((softenedFunctor M F).map f)).symm }
  refine ⟨{
    μ := μF
    left_unit := fun X => IsIso.hom_inv_id _
    right_unit := fun X => by
      change (softenedFunctor M F).map ((softenedUnit M F).app X) ≫
        inv ((softenedUnit M F).app ((softenedFunctor M F).obj X)) = 𝟙 _
      rw [hboth.2 X]
      exact IsIso.hom_inv_id _
    assoc := fun X => by
      have : IsIso ((softenedUnit M F).app
          ((softenedFunctor M F).obj ((softenedFunctor M F).obj X))) :=
        hboth.1 ((softenedFunctor M F).obj X)
      apply (cancel_epi ((softenedUnit M F).app
        ((softenedFunctor M F).obj ((softenedFunctor M F).obj X)))).1
      have hLHS :
          (softenedUnit M F).app ((softenedFunctor M F).obj ((softenedFunctor M F).obj X)) ≫
            (softenedFunctor M F).map (μF.app X) ≫ μF.app X = μF.app X := by
        rw [← hboth.2 ((softenedFunctor M F).obj X), ← Category.assoc,
          ← (softenedFunctor M F).map_comp]
        have hcancel : (softenedUnit M F).app ((softenedFunctor M F).obj X) ≫ μF.app X =
            𝟙 ((softenedFunctor M F).obj X) :=
          IsIso.hom_inv_id _
        simp [hcancel]
      have hRHS :
          (softenedUnit M F).app ((softenedFunctor M F).obj ((softenedFunctor M F).obj X)) ≫
            μF.app ((softenedFunctor M F).obj X) ≫ μF.app X = μF.app X := by
        rw [← Category.assoc]
        have hcancel :
            (softenedUnit M F).app ((softenedFunctor M F).obj ((softenedFunctor M F).obj X)) ≫
              μF.app ((softenedFunctor M F).obj X) =
              𝟙 ((softenedFunctor M F).obj ((softenedFunctor M F).obj X)) :=
          IsIso.hom_inv_id _
        simp [hcancel]
      exact hLHS.trans hRHS.symm
    idempotent := fun X => by
      change IsIso (inv ((softenedUnit M F).app ((softenedFunctor M F).obj X)))
      infer_instance
  }⟩
