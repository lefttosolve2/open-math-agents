import OMAStatements.S_mo_201838
import Mathlib
open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_201838 OMA.S_mo_201838.Vertex
private theorem path_target {x y : Vertex} (f : Quiver.Path x y) : y = P → x = P := by
  induction f with
  | nil => exact id
  | @cons b c f e ih =>
    rintro rfl
    rcases e.down with h | h
    · rcases h.2 with h | h <;> cases h
    · cases h.2

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r h
  let ca : Quiver.Path C A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cb : Quiver.Path C B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  obtain ⟨h⟩ := h
  have f := h.lift (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map ca)
    ((CategoryTheory.Quotient.functor r).map cb))
  have inv : ∀ {a b : CategoryTheory.Quotient r} (g : a ⟶ b), b.as = P → a.as = P := by
    intro a b g
    induction g using CategoryTheory.Quotient.induction with
    | h g => exact path_target g
  have bad : C = P := inv f rfl
  cases bad
