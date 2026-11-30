import Mathlib

namespace OMA.S_mo_357473

/-- Every product of `r` distinct odd primes is in the range of
`n ↦ n + φ(n)` on positive integers. -/
def CoversProducts (r : ℕ) : Prop :=
  ∀ q : Fin r → ℕ, Function.Injective q →
    (∀ i, (q i).Prime ∧ Odd (q i)) →
    ∃ n : ℕ, 0 < n ∧ n + n.totient = ∏ i, q i

/-- MathOverflow 357473 asks whether there is a least positive number
of odd prime factors with this covering property. -/
theorem main : ∃ r : ℕ, IsLeast {s : ℕ | 0 < s ∧ CoversProducts s} r := by
  sorry

end OMA.S_mo_357473
