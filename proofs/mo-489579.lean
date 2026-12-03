import OMAStatements.S_mo_489579
import Mathlib

namespace OMA.X_mo_489579

open CategoryTheory OMA.S_mo_489579

variable {C : Type} [Category.{0} C] (M : Monad C) (F : OrthogonalFactorizationSystem C)

lemma mapSpec {X Y : C} (f : X ⟶ Y) :
    softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
      softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f := by
  exact Classical.choose_spec
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

lemma fac (X : C) : softenedUnitApp M F X ≫ softenedRightApp M F X = M.η.app X :=
  (unitFac M F X).fac

lemma eq_id (X : C) (e : softenedObj M F X ⟶ softenedObj M F X)
    (h1 : softenedUnitApp M F X ≫ e = softenedUnitApp M F X)
    (h2 : e ≫ softenedRightApp M F X = softenedRightApp M F X) : e = 𝟙 _ := by
  have hu := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X) (unitFac M F X).hi
    (unitFac M F X).hp (softenedUnitApp M F X) (softenedRightApp M F X) rfl
  exact hu.unique ⟨h1, h2⟩ ⟨by simp, by simp⟩

noncomputable def ρ (X : C) : softenedObj M F (softenedObj M F X) ⟶ M.obj X :=
  softenedRightApp M F (softenedObj M F X) ≫ M.map (softenedRightApp M F X) ≫ M.μ.app X

lemma aρ (X : C) :
    softenedUnitApp M F (softenedObj M F X) ≫ ρ M F X = softenedRightApp M F X := by
  have nat := M.η.naturality (softenedRightApp M F X)
  simp only [Functor.id_map] at nat
  rw [ρ, ← Category.assoc, fac, ← Category.assoc, ← nat, Category.assoc, M.left_unit]
  exact Category.comp_id _

lemma bρ (X : C) :
    softenedMap M F (softenedUnitApp M F X) ≫ ρ M F X = softenedRightApp M F X := by
  rw [ρ, ← Category.assoc, (mapSpec M F (softenedUnitApp M F X)).2, Category.assoc,
    ← Category.assoc (M.map _), ← M.map_comp, fac, M.right_unit]
  exact Category.comp_id _

lemma key (X : C)
    (h : IsIso (softenedUnitApp M F (softenedObj M F X)) ∨
      IsIso (softenedMap M F (softenedUnitApp M F X))) :
    softenedUnitApp M F (softenedObj M F X) = softenedMap M F (softenedUnitApp M F X) := by
  set a := softenedUnitApp M F (softenedObj M F X)
  set b := softenedMap M F (softenedUnitApp M F X)
  have hab : softenedUnitApp M F X ≫ a = softenedUnitApp M F X ≫ b :=
    ((mapSpec M F (softenedUnitApp M F X)).1).symm
  have ha := aρ M F X
  have hb := bρ M F X
  rcases h with h | h
  · have he := eq_id M F X (b ≫ inv a) (by rw [← Category.assoc, ← hab]; simp)
      (by
        have : inv a ≫ softenedRightApp M F X = ρ M F X := by
          rw [IsIso.inv_comp_eq, ha]
        rw [Category.assoc, this, hb])
    rw [IsIso.comp_inv_eq, Category.id_comp] at he
    exact he.symm
  · have he := eq_id M F X (a ≫ inv b) (by rw [← Category.assoc, hab]; simp)
      (by
        have : inv b ≫ softenedRightApp M F X = ρ M F X := by
          rw [IsIso.inv_comp_eq, hb]
        rw [Category.assoc, this, ha])
    rw [IsIso.comp_inv_eq, Category.id_comp] at he
    exact he

end OMA.X_mo_489579

open CategoryTheory OMA.X_mo_489579 OMA.S_mo_489579 in
theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ hiso
  set T := softenedFunctor M F with hT
  set l := softenedUnit M F with hl
  have heq : ∀ X, l.app (T.obj X) = T.map (l.app X) := by
    intro X
    apply key M F X
    rcases hiso with h | h
    · exact Or.inl (h X)
    · exact Or.inr (h X)
  have hIso : ∀ X, IsIso (l.app (T.obj X)) := by
    rcases hiso with h | h
    · exact h
    · intro X
      rw [heq]
      exact h X
  let μ : T ⋙ T ⟶ T :=
    { app := fun X => inv (l.app (T.obj X))
      naturality := by
        intro X Y f
        have nat := l.naturality (T.map f)
        simp only [Functor.id_map] at nat
        simp only [Functor.comp_map]
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact nat.symm }
  refine ⟨⟨μ, ?_, ?_, ?_, ?_⟩⟩
  · intro X
    have : T.map (inv (l.app (T.obj X))) = inv (l.app (T.obj (T.obj X))) := by
      rw [Functor.map_inv]
      congr 1
      exact (heq (T.obj X)).symm
    show T.map (inv (l.app (T.obj X))) ≫ _ = _
    rw [this]
  · intro X
    show l.app (T.obj X) ≫ inv (l.app (T.obj X)) = _
    simp
    rfl
  · intro X
    show T.map (l.app X) ≫ inv (l.app (T.obj X)) = _
    rw [← heq]
    simp
    rfl
  · intro X
    show IsIso (inv (l.app (T.obj X)))
    infer_instance
