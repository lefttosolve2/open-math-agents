import OMAStatements.S_mo_285967
import Mathlib

-- Problem: mo-285967
-- Upstream: https://mathoverflow.net/questions/285967
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux285967

open CategoryTheory

abbrev E : Type := Discrete PEmpty.{1}

def gE (B : Type) [SmallCategory B] : E ⥤ B := Functor.empty B
def fE : E ⥤ Type := Functor.empty _
def cE (B : Type) [SmallCategory B] : B ⥤ Type := (Functor.const B).obj PEmpty
def aE (B : Type) [SmallCategory B] (L : B ⥤ Type) : fE ⟶ gE B ⋙ L :=
  { app := fun X => X.as.elim, naturality := fun X => X.as.elim }

theorem full_faithful {C : Type 1} [Category.{0} C] (F : E ⥤ C) : F.Full ∧ F.Faithful :=
  ⟨⟨fun {X} => X.as.elim⟩, ⟨fun {X} => X.as.elim⟩⟩

theorem full_faithful' {C : Type} [SmallCategory C] (F : E ⥤ C) : F.Full ∧ F.Faithful :=
  ⟨⟨fun {X} => X.as.elim⟩, ⟨fun {X} => X.as.elim⟩⟩

theorem isLKE (B : Type) [SmallCategory B] : (cE B).IsLeftKanExtension (aE B (cE B)) := by
  refine ⟨⟨Limits.IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk
    { app := fun b => TypeCat.ofHom (fun x : PEmpty => x.elim), naturality := ?_ } ?_) ?_⟩⟩
  · intro b b' u
    ext x
    exact x.elim
  · ext X
    exact X.as.elim
  · intro Y m
    ext b x
    exact x.elim

theorem emp (B : Type) [SmallCategory B] (L : B ⥤ Type) (α : fE ⟶ gE B ⋙ L)
    (h : L.IsLeftKanExtension α) (b : B) : L.obj b → False := by
  intro x
  have t := L.descOfIsLeftKanExtension α (cE B) (aE B (cE B))
  exact (t.app b x : PEmpty).elim

end OMA.Aux285967

open CategoryTheory OMA.Aux285967 in
theorem OMA.solution : type_of% @OMA.S_mo_285967.main := by
  constructor
  · refine ⟨E, SingleObj ℕ, inferInstance, inferInstance, gE _, fE, (full_faithful' _).1,
      (full_faithful' _).2, (full_faithful _).1, (full_faithful _).2,
      ⟨cE _, aE _ _, isLKE _⟩, ?_⟩
    intro L α h hf
    have e : L.map (X := SingleObj.star ℕ) (Y := SingleObj.star ℕ) (0 : ℕ)
        = L.map (X := SingleObj.star ℕ) (Y := SingleObj.star ℕ) (1 : ℕ) := by
      ext x
      exact (emp _ L α h _ x).elim
    have := hf.map_injective e
    exact absurd this Nat.zero_ne_one
  · refine ⟨E, Fin 2, inferInstance, inferInstance, gE _, fE, (full_faithful' _).1,
      (full_faithful' _).2, (full_faithful _).1, (full_faithful _).2,
      ⟨cE _, aE _ _, isLKE _⟩, ?_⟩
    intro L α h hr
    have u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have hi : IsIso (L.map u) := by
      rw [isIso_iff_bijective]
      exact ⟨fun x => (emp _ L α h _ x).elim, fun y => (emp _ L α h _ y).elim⟩
    have := isIso_of_reflects_iso u L
    have v := inv u
    exact absurd (leOfHom v) (by decide)
