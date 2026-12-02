import Mathlib

/-!
# Furstenberg's topology and primes congruent to three modulo four

Source: https://mathoverflow.net/questions/354786
Credit: @marcusbuffett

The question asks for another application of Furstenberg's topology on the
integers. A set is open in this topology if each point lies in a whole
two-sided arithmetic progression contained in the set.
-/

namespace OMA.S_mo_354786

def ProgressionOpen (U : Set ℤ) : Prop :=
  ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ ∀ k : ℤ, x + (m : ℤ) * k ∈ U

/-- The residue class of minus one modulo four, with the multiples of
any finite list of primes removed, is open and contains a positive
integer having a prime divisor congruent to three modulo four. -/
theorem main :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      let U : Set ℤ := {x | x % 4 = 3 ∧ ∀ p ∈ s, ¬ (p : ℤ) ∣ x}
      ProgressionOpen U ∧ ∃ n p : ℕ,
        (n : ℤ) ∈ U ∧ p.Prime ∧ p % 4 = 3 ∧ p ∣ n ∧ p ∉ s := by
  sorry

end OMA.S_mo_354786
