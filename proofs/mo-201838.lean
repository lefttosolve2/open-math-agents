import OMAStatements.S_mo_201838
import Mathlib

open OMA.S_mo_201838

/-!
No edge of the quiver ends at P, so the only path into P is the empty path at P; in particular
there is no path from C to P. If the fan at P were a product, the competing cone at C (the edges
C to A and C to B) would give a morphism from C to P in the quotient, which comes (the quotient
functor is full) from a path from C to P: impossible. This holds for every relation r.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r hr
  obtain ⟨h⟩ := hr
  have key : ∀ {x y : Vertex} (_ : Quiver.Path x y),
      y = Vertex.P → x = Vertex.P := by
    intro x y p
    induction p with
    | nil => exact id
    | cons _ e _ =>
      intro hy
      subst hy
      obtain ⟨he⟩ := e
      rcases he with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> cases h1
  let F := CategoryTheory.Quotient.functor r
  let ca : Quiver.Path Vertex.C Vertex.A :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cb : Quiver.Path Vertex.C Vertex.B :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  let g : F.obj Vertex.C ⟶ F.obj Vertex.P :=
    h.lift (BinaryFan.mk (F.map ca) (F.map cb))
  let q := F.preimage g
  have hp := key (x := Vertex.C) (y := Vertex.P)
    (show Quiver.Path Vertex.C Vertex.P from q) rfl
  cases hp
