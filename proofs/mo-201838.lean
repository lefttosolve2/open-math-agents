import OMAStatements.S_mo_201838
import Mathlib

namespace MO201838Aux

open CategoryTheory CategoryTheory.Limits OMA.S_mo_201838

theorem noPath : ∀ {x y : Vertex} (_ : Quiver.Path x y), y = Vertex.P → x = Vertex.P := by
  intro x y p hy
  cases p with
  | nil => exact hy
  | cons q e =>
    subst hy
    have h : ((_ = Vertex.P ∨ _ = Vertex.C) ∧ (Vertex.P = Vertex.A ∨ Vertex.P = Vertex.B)) ∨
        (_ ≠ Vertex.T ∧ Vertex.P = Vertex.T) := e.down
    rcases h with ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h

def qa : Quiver.Path Vertex.C Vertex.A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
def qb : Quiver.Path Vertex.C Vertex.B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩

end MO201838Aux

open CategoryTheory CategoryTheory.Limits OMA.S_mo_201838 MO201838Aux in
theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨hl⟩
  let s := BinaryFan.mk ((CategoryTheory.Quotient.functor r).map qa)
    ((CategoryTheory.Quotient.functor r).map qb)
  have f : (CategoryTheory.Quotient.functor r).obj (Vertex.C : Paths Vertex) ⟶
      (CategoryTheory.Quotient.functor r).obj (Vertex.P : Paths Vertex) := hl.lift s
  obtain ⟨p, -⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  have hp : Quiver.Path Vertex.C Vertex.P := p
  have := noPath hp rfl
  cases this
