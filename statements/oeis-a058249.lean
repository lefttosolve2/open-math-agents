import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find

/-!
# A058249: the prime gap across a power of two

Source: https://oeis.org/A058249
Credit: @speech115

The endpoints are inclusive, so the term at index 1 is zero. The average
spacing log(2^n) provides the scale g. We state the upper bound O(g^2)
conditional on Cramér's prime-gap conjecture, as in T. D. Noe's comment.
An upper bound does not require that gaps of that size occur at powers of two.
-/

namespace OMA.S_oeis_a058249

def lowerPrime (x : ℕ) := Nat.findGreatest Nat.Prime x

noncomputable def upperPrime (x : ℕ) := Nat.find (Nat.exists_infinite_primes x)

noncomputable def gap (n : ℕ) := upperPrime (2^n) - lowerPrime (2^n)

/-- Cramér's O(log(p)^2) bound on all sufficiently large consecutive prime gaps. -/
def CramerBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ P : ℕ, ∀ p q : ℕ, P ≤ p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → ((q - p : ℕ) : ℝ) ≤ C * (Real.log p)^2

theorem main : CramerBound → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    (gap n : ℝ) ≤ C * ((n : ℝ) * Real.log 2)^2 := by
  sorry

end OMA.S_oeis_a058249
