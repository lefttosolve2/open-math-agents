import OMAStatements.S_mo_380218

-- Reduction mo-380218.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_380218_R1

open OMA.S_mo_380218

def H1 : Prop := (∀ H : FiniteGraph, HasUniversalImplication H ↔
      (∀ u, degree H u ≤ 3) ∧
      ∀ G S : FiniteGraph, G.order ≤ H.order + 4 → Contraction G S →
        IsSubdivision H S → IsInducedTopologicalMinor H G.graph)

def H2 : Prop := (∀ H : FiniteGraph, (∀ u, degree H u ≤ 2) → HasUniversalImplication H)

def H3 : Prop := (∀ H : FiniteGraph, HasUniversalImplication H →
      ∀ u, degree H u = 3 → ∃ v w, H.graph.Adj u v ∧ H.graph.Adj u w ∧ H.graph.Adj v w)

def H4 : Prop := (∀ H : FiniteGraph, IsInducedTopologicalMinor H (oneSubdivision H).lineGraph ↔
      ∃ F T : FiniteGraph, Nonempty (SimpleGraph.Copy F.graph (oneSubdivision H)) ∧
        Relation.ReflTransGen DegreeTwoContraction F T ∧ Nonempty (T.graph.lineGraph ≃g H.graph))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_380218.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_380218_R1
