import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
Source: https://mathoverflow.net/questions/176680 (Q1)

Bound the number of leaves in lexicographic edge-addition/contraction with
the question's K₄ test and forced contractions. Keep the smaller label under
contraction. A least active vertex is the pivot for any unforced split until
it becomes universal. A universal pivot stays adjacent to every other active
vertex, so it can be removed from the working graph and counted against the
color budget. With two removed universal vertices, an edge between remaining
vertices gives a K₄, and adding any missing edge would give a K₄. Thus no
two-way split is possible with only one color left.

The trace permits early stops and arbitrary single-child contractions that
keep the pivot. In particular it covers either choice of when to stop after
finding a coloring, and any choice among forced contractions. Leaf count
bounds the number of split calls. Unary paths have polynomial length since
every transition adds an edge or removes an active vertex.
-/
namespace OMA.S_mo_176680

abbrev Edges := ℕ → ℕ → Prop

def addEdge (E : Edges) (u v : ℕ) : Edges :=
  fun x y => E x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def contract (E : Edges) (u v : ℕ) : Edges :=
  fun x y => E x y ∨ (x = u ∧ E v y) ∨ (y = u ∧ E x v)

/-- Only pairs of distinct active labels are queried. A universal pivot
is dropped from the active set when its color is reserved. -/
inductive Trace : ℕ → Finset ℕ → Edges → ℕ → ℕ → Prop
  | stop {k S E a} : Trace k S E a 1
  | force {k S E a u v leaves} (keep : u ∈ S) (remove : v ∈ S)
      (order : u < v) (preserve : a ≠ v)
      (child : Trace k (S.erase v) (contract E u v) a leaves) :
      Trace k S E a leaves
  | advance {k S E a b leaves} (budget : 2 ≤ k)
      (universal : ∀ v ∈ S.erase a, E a v)
      (child : Trace (k - 1) (S.erase a) E b leaves) :
      Trace k S E a leaves
  | split {k S E a v left right} (budget : 2 ≤ k) (other : v ∈ S.erase a)
      (nonedge : ¬ E a v)
      (added : Trace k S (addEdge E a v) a left)
      (merged : Trace k (S.erase v) (contract E a v) a right) :
      Trace k S E a (left + right)

theorem main :
    ∀ (S : Finset ℕ) (E : Edges) (pivot leaves : ℕ),
      Trace 3 S E pivot leaves → leaves ≤ 3 ^ (S.erase pivot).card := by
  sorry

end OMA.S_mo_176680
