import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! [Left to Solve](https://lefttosolve.com/p/oeis-a399147) · [OEIS A399147](https://oeis.org/A399147)

The two claims concern triple concurrence and the number of distinct proper
side-crossing points of regular polygons aligned by a side midpoint. -/

namespace OMA.S_oeis_a399147

abbrev Plane := ℝ × ℝ

noncomputable def vertex (n j : ℕ) : Plane :=
  let angle := (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)
  (Real.cos angle, Real.sin angle)

/-- A polygon boundary with all its vertices omitted. -/
def sideInteriors (n : ℕ) : Set Plane :=
  ⋃ j : Fin n, openSegment ℝ (vertex n j.val) (vertex n ((j.val + 1) % n))

def properCrossings (n : ℕ) : Set Plane :=
  { x | ∃ m k : ℕ, 3 ≤ m ∧ m < k ∧ k ≤ n ∧ x ∈ sideInteriors m ∧ x ∈ sideInteriors k }

/-- Equality of 2-adic valuations for positive natural numbers. -/
def sameTwoAdicValuation (m k : ℕ) : Prop :=
  ∀ e : ℕ, 2^e ∣ m ↔ 2^e ∣ k

open scoped BigOperators

noncomputable def predictedCount (n : ℕ) : ℕ := by
  classical
  exact 2 * ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Ico 3 k,
    (m - if sameTwoAdicValuation m k then Nat.gcd m k else 0)

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (∀ (a b c : ℕ) (x : Plane), 3 ≤ a → a < b → b < c → c ≤ n →
        x ∈ sideInteriors a → x ∈ sideInteriors b → x ∈ sideInteriors c → False) ∧
      (properCrossings n).ncard = predictedCount n := by
  sorry

end OMA.S_oeis_a399147
