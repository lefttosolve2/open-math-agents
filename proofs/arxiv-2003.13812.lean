import OMAStatements.S_arxiv_2003_13812
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨unit⟩, ⟨counit⟩⟩
    let e := Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
    let adj : Bicategory.Adjunction e.hom e.inv := {
      unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := congrArg Iso.hom e.left_triangle
      right_triangle := congrArg Iso.hom e.right_triangle }
    exact ⟨g, adj, inferInstanceAs (IsIso e.unit.hom), inferInstanceAs (IsIso e.counit.hom)⟩
  · rintro ⟨g, adj, hu, hc⟩
    exact ⟨g, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩
