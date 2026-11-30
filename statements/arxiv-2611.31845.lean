import Mathlib

open scoped BigOperators

/-!
# Counting levels and triangles in a rooted orientation of a tree

Source: https://arxiv.org/abs/2611.31845, Lemma 2.1, Chenghao Xiang and Fayou Zhao.

Use the predecessor map and the finite successor sets induced by the reference
ray. Each vertex has at least a direct successors. The levels are the sets
of descendants at each depth, the base is the last level, and the triangle
is the union of its levels. Counting measure gives the two inequalities of
Lemma 2.1.
-/

namespace OMA.S_arxiv_2611_31845

def level {V : Type} [DecidableEq V] (children : V → Finset V) (x : V) :
    ℕ → Finset V
  | 0 => {x}
  | n+1 => (level children x n).biUnion children

def triangle {V : Type} [DecidableEq V] (children : V → Finset V) (x : V) (h : ℕ) :
    Finset V := (Finset.range (h+1)).biUnion (level children x)

theorem main : ∀ (V : Type) [DecidableEq V] (parent : V → V) (children : V → Finset V)
    (a : ℕ), 2 ≤ a → (∀ x, a ≤ (children x).card) →
    (∀ x y, y ∈ children x ↔ parent y = x) →
    ∀ (x : V) (h : ℕ),
      (∀ k ≤ h, a^k * ((level children x h).image (parent^[k])).card ≤
        (level children x h).card) ∧
      ((triangle children x h).card : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) *
        (level children x h).card := by
  sorry

end OMA.S_arxiv_2611_31845