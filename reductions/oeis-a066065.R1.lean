import OMAStatements.S_oeis_a066065
import Mathlib

/-! # Reduction oeis-a066065.R1 - prime concatenation `p q` with `q < p`, table vs tail

The conjecture: for every prime `p ≥ 5` some prime `q < p` makes the decimal
concatenation `p q` prime (A066065 records `a(k) < prime(k)` for `k > 2`).
Split at `p = 1000`:

* `H1` : primes `5 ≤ p ≤ 1000`, discharged by a finite table of witnesses `q`
  (each prime in this range has a computationally checkable `q < p`; primality
  of the concatenation of a table entry is certifiable).
* `H2` : primes `p > 1000`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a066065_R1

/-- Table range: primes `5 ≤ p ≤ 1000` have a smaller prime witness `q`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 1000 → ∃ q : ℕ, q.Prime ∧ q < p ∧
    (OMA.S_oeis_a066065.concat p q).Prime

/-- Tail: every prime `p > 1000` has a smaller prime witness `q`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → ∃ q : ℕ, q.Prime ∧ q < p ∧
    (OMA.S_oeis_a066065.concat p q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066065.main := by
  intro h1 h2 p hp h5
  rcases Nat.lt_or_ge p 1001 with hb | hb
  · exact h1 p hp h5 (by omega)
  · exact h2 p hp (by omega)

end OMA.R_oeis_a066065_R1
