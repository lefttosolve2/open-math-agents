import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Connecting a uniform sample by gridline rope

Source: https://mathoverflow.net/questions/60653

We use the gridline-ropes version confirmed by the questioner. Sampling
uniformly without replacement gives the uniform law on k-element subsets.
On the grid, a used unit edge costs one unit of rope. A rope network is
represented by its set of lattice vertices and its connected subgraph
of unit edges. A junction in the interior of a unit edge cannot lead
off that edge along a different gridline. Dangling partial unit edges
can be dropped, and all repeated traversals of a used edge can be merged.

The formula enumerates grid vertex sets of size at most n+1 whose
induced graph is connected. For each nonempty family of these sets,
it uses the number of k-element subsets of their intersection.
-/

namespace OMA.S_mo_60653

open Finset

abbrev Vertex (l b : ℕ) := Fin l × Fin b

def grid (l b : ℕ) : SimpleGraph (Vertex l b) where
  Adj u v := ((u.1.val : ℤ) - v.1.val).natAbs +
      ((u.2.val : ℤ) - v.2.val).natAbs = 1
  symm := ⟨by
    intro u v h
    rw [← Int.natAbs_neg ((u.1.val : ℤ) - v.1.val), neg_sub,
        ← Int.natAbs_neg ((u.2.val : ℤ) - v.2.val), neg_sub] at h
    exact h⟩
  loopless := ⟨by simp⟩

/-- Connecting the terminals by at most n unit edges, allowing extra vertices. -/
def rope {l b : ℕ} (n : ℕ) (terminals : Finset (Vertex l b)) : Prop :=
  ∃ W : Finset (Vertex l b), terminals ⊆ W ∧
    ∃ H : SimpleGraph (↥W),
      H ≤ (grid l b).induce (W : Set (Vertex l b)) ∧
      H.Connected ∧ Nat.card H.edgeSet ≤ n

noncomputable def admissible (l b n : ℕ) : Finset (Finset (Vertex l b)) := by
  classical
  exact Finset.univ.powerset.filter fun W =>
    W.card ≤ n + 1 ∧ ((grid l b).induce (W : Set (Vertex l b))).Connected

noncomputable def successes (l b k n : ℕ) : Finset (Finset (Vertex l b)) := by
  classical
  exact (Finset.univ.powersetCard k).filter fun T => rope n T

noncomputable def probability (l b k n : ℕ) : ℚ :=
  (successes l b k n).card / ((l*b).choose k : ℚ)

noncomputable def formula (l b k n : ℕ) : ℤ := by
  classical
  exact ∑ t : (admissible l b n).powerset.filter (·.Nonempty),
    (-1 : ℤ) ^ (t.val.card + 1) *
      ((t.val.inf' (Finset.mem_filter.mp t.property).2 id).card.choose k : ℤ)

theorem main :
    (∀ l b n (T : Finset (Vertex l b)), rope n T ↔
      ∃ W ∈ admissible l b n, T ⊆ W) ∧
    (∀ l b k n, (successes l b k n).card = formula l b k n) ∧
    (∀ l b k n, k ≤ l*b →
      0 < (l*b).choose k ∧
      probability l b k n = (formula l b k n : ℚ) / ((l*b).choose k : ℚ)) := by
  sorry

end OMA.S_mo_60653
