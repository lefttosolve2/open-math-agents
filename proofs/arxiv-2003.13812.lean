import OMAStatements.S_arxiv_2003_13812
import Mathlib

namespace OMA.P_arxiv_2003_13812

open CategoryTheory Bicategory

universe w v u

/-- An equivalence datum (two 2-isomorphisms) can be improved to an adjunction with the same
unit and an adjusted counit, both invertible. -/
theorem forward {B : Type u} [Bicategory.{w, v} B] {x y : B} (f : x ⟶ y) (g : y ⟶ x)
    (eta : 𝟙 x ≅ f ≫ g) (eps : g ≫ f ≅ 𝟙 y) :
    ∃ adj : Bicategory.Adjunction f g, IsIso adj.unit ∧ IsIso adj.counit := by
  refine ⟨⟨eta.hom, (adjointifyCounit eta eps).hom,
    (Equivalence.mkOfAdjointifyCounit eta eps).left_triangle_hom,
    (Equivalence.mkOfAdjointifyCounit eta eps).right_triangle_hom⟩, ?_, ?_⟩
  · exact inferInstanceAs (IsIso eta.hom)
  · exact inferInstanceAs (IsIso (adjointifyCounit eta eps).hom)

end OMA.P_arxiv_2003_13812

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13812.main := by
  intro B _ x y f
  constructor
  · rintro ⟨g, ⟨eta⟩, ⟨eps⟩⟩
    exact ⟨g, OMA.P_arxiv_2003_13812.forward f g eta eps⟩
  · rintro ⟨g, adj, hu, hc⟩
    have := hu
    have := hc
    exact ⟨g, ⟨CategoryTheory.asIso adj.unit⟩, ⟨CategoryTheory.asIso adj.counit⟩⟩
