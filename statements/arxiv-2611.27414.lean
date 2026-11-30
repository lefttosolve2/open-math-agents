import Mathlib

/-!
# Difference graphs of subgroups

Source: https://arxiv.org/abs/2611.27414, Lemma 2.1.
Author: Pallabi Manna.

A difference edge belongs to the enhanced power graph and is excluded
from the power graph. Only endpoints of such edges are vertices.
-/

namespace OMA.S_arxiv_2611_27414

def differenceAdj {G : Type} [Group G] (x y : G) : Prop :=
  IsCyclic (Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup G) ∧
    x ∉ Subgroup.zpowers y ∧ y ∉ Subgroup.zpowers x

def Vertex (G : Type) [Group G] := {x : G // ∃ y : G, differenceAdj x y}

def differenceGraph (G : Type) [Group G] : SimpleGraph (Vertex G) where
  Adj x y := differenceAdj x.1 y.1
  symm := ⟨fun {x y} h => by
    refine ⟨?_, h.2.2, h.2.1⟩
    change IsCyclic (Subgroup.zpowers y.1 ⊔ Subgroup.zpowers x.1 : Subgroup G)
    rw [sup_comm]
    exact h.1⟩
  loopless := ⟨fun x h => h.2.1 (Subgroup.mem_zpowers x.1)⟩

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (differenceGraph H).IsIndContained (differenceGraph G) := by
  sorry

end OMA.S_arxiv_2611_27414