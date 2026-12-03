import OMAStatements.S_arxiv_2003_13812

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    refine ⟨g, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩, ?_, ?_⟩
    · exact inferInstanceAs (IsIso e.unit.hom)
    · exact inferInstanceAs (IsIso e.counit.hom)
  · rintro ⟨g, adj, hη, hε⟩
    exact ⟨g, ⟨asIso adj.unit⟩, ⟨asIso adj.counit⟩⟩
