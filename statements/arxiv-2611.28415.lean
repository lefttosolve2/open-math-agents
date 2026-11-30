import Mathlib

/-!
# A directed cut bound with loops allowed

Source: https://arxiv.org/abs/2611.28415, Proposition 1.2, by Thomas Karam.

A finite directed graph admits disjoint vertex sets with at least
one quarter of its nonloop edges directed from the first set to
the second. Loops are allowed in the edge set.
-/

namespace OMA.S_arxiv_2611_28415

def nonloops {V : Type} [DecidableEq V] (E : Finset (V × V)) : Finset (V × V) :=
  E.filter (fun e => e.1 ≠ e.2)

def crossing {V : Type} [DecidableEq V] (E : Finset (V × V)) (X Y : Finset V) :
    Finset (V × V) :=
  E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
      ∃ X Y : Finset V, Disjoint X Y ∧ (nonloops E).card ≤ 4 * (crossing E X Y).card := by
  sorry

end OMA.S_arxiv_2611_28415