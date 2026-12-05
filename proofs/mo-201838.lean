import OMAStatements.S_mo_201838
open OMA.S_mo_201838
open CategoryTheory CategoryTheory.Limits
open Vertex
namespace OMAAux_S_mo_201838
open CategoryTheory CategoryTheory.Limits
theorem main_aux : ∀ r : HomRel (Paths Vertex),
    ¬ Nonempty (IsLimit (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map pa)
      ((CategoryTheory.Quotient.functor r).map pb)))  := by
  rintro r ⟨h⟩
  let Q := CategoryTheory.Quotient.functor r
  let ca : Quiver.Path Vertex.C Vertex.A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cb : Quiver.Path Vertex.C Vertex.B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  have f := h.lift (BinaryFan.mk (Q.map (X := Vertex.C) (Y := Vertex.A) ca) (Q.map (X := Vertex.C) (Y := Vertex.B) cb))
  have f' : Q.obj Vertex.C ⟶ Q.obj Vertex.P := f
  obtain ⟨p, _⟩ := Q.map_surjective f'
  change Quiver.Path Vertex.C Vertex.P at p
  cases p with
  | cons q e =>
    rcases e with ⟨⟨_, h1 | h1⟩ | ⟨_, h1⟩⟩ <;> exact Vertex.noConfusion h1
end OMAAux_S_mo_201838

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by exact @OMAAux_S_mo_201838.main_aux
