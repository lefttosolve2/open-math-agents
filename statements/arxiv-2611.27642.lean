import Mathlib

/-!
# The prime index elements graph is bipartite

Source: https://arxiv.org/abs/2611.27642, Lemma 2.6.
Authors: Pallabi Manna and Santanu Mandal.

The two parts are given by the parity of the number of prime factors,
counted with multiplicity, of each element's order.
-/

namespace OMA.S_arxiv_2611_27642

def down {G : Type} [Group G] (x y : G) : Prop :=
  Subgroup.zpowers y < Subgroup.zpowers x ∧
    ((Subgroup.zpowers y).relIndex (Subgroup.zpowers x)).Prime

def graph (G : Type) [Group G] : SimpleGraph G where
  Adj x y := down x y ∨ down y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => (h.elim And.left And.left).false⟩

def evenVertices (G : Type) [Group G] : Set G :=
  {x | ArithmeticFunction.cardFactors (orderOf x) % 2 = 0}

def oddVertices (G : Type) [Group G] : Set G :=
  {x | ArithmeticFunction.cardFactors (orderOf x) % 2 = 1}

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (graph G).IsBipartiteWith (evenVertices G) (oddVertices G) ∧
    (graph G).CliqueFree 3 := by
  sorry

end OMA.S_arxiv_2611_27642