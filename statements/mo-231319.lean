import Mathlib

/-!
# What is the independence number of this graph which is a generalization of a Kneser graph?

Source: https://mathoverflow.net/questions/231319
Credit: @wadimiusz

The question: let 𝔄 = {1, 2, …, 8}. The vertices are all A = ({a,b,c}, {d,e}) with a, b, c, d, e ∈ 𝔄
distinct. Two vertices ({a,b,c}, {d,e}) and ({f,g,h}, {k,l}) are adjacent if {a,b,c} = {f,g,h} and
{a,b,c,d,e} ∩ {f,g,h,k,l} = {a,b,c}, or if {d,e} = {k,l} and {a,b,c,d,e} ∩ {f,g,h,k,l} = {d,e}.
What is the independence number of this graph?

The question asks for a value, so a value has to be stated. The page does not give one: its answers
give an independent set of 194 vertices and the bound 56 · 4 = 224 (the graph splits into 56
Petersen graphs plus a perfect matching), so 194 ≤ α ≤ 224 there. We state α = 222, found by
computer search (2026-11-30):
* an independent set of 222 vertices was found with OR-Tools CP-SAT and checked edge by edge;
* 223 is impossible: for a fixed triple T the 10 vertices (T, P) form a Petersen graph (P ranges
  over the 2-subsets of the 5 elements outside T, adjacent when disjoint), whose independence
  number is 4, so 223 vertices need 55 of the 56 triples with 4 vertices and one with 3. The
  symmetric group on 𝔄 acts on the graph and transitively on triples, so the triple with 3 may be
  taken to be {1,2,3}. With that, CP-SAT and HiGHS both report the system infeasible.
A disproof of `main` would show that this value is wrong.

Conventions:
* 𝔄 = {1, …, 8} is `Fin 8` (renaming the elements gives an isomorphic graph, with the same
  independence number).
* A vertex is a pair `(T, P)` of finite subsets of `Fin 8` with `T.card = 3`, `P.card = 2` and
  `Disjoint T P`: exactly the pairs ({a,b,c}, {d,e}) with a, b, c, d, e distinct.
* `adjRel` is the source's condition taken literally, with `T ∪ P` for {a,b,c,d,e}. It is
  symmetric and never holds for `v = w` (then the intersection is `T ∪ P`, which has 5 elements),
  so `SimpleGraph.fromRel adjRel`, which adds `v ≠ w` and symmetrizes, is exactly the graph of the
  question.
* The independence number is Mathlib's `SimpleGraph.indepNum`.
-/

namespace OMA.S_mo_231319

/-- The vertices: a 3-subset and a disjoint 2-subset of {1, …, 8} (modelled as `Fin 8`). -/
abbrev Vtx := {x : Finset (Fin 8) × Finset (Fin 8) // x.1.card = 3 ∧ x.2.card = 2 ∧ Disjoint x.1 x.2}

/-- The adjacency condition of the question, literally. -/
def adjRel (v w : Vtx) : Prop :=
  (v.1.1 = w.1.1 ∧ (v.1.1 ∪ v.1.2) ∩ (w.1.1 ∪ w.1.2) = v.1.1) ∨
    (v.1.2 = w.1.2 ∧ (v.1.1 ∪ v.1.2) ∩ (w.1.1 ∪ w.1.2) = v.1.2)

/-- The graph of the question. -/
def G : SimpleGraph Vtx := SimpleGraph.fromRel adjRel

/-- The independence number of the graph is 222. -/
theorem main : G.indepNum = 222 := by
  sorry

end OMA.S_mo_231319
