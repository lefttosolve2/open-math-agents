import OMAStatements.S_oeis_a085298
import Mathlib

/-! # Reduction oeis-a085298.R1 - reversed prime powers, table vs tail

The conjecture: for every prime `p` some exponent `x ≥ 1` makes the decimal
reversal of `p ^ x` prime (A085298 records the least such `x`; it is
conjectured that one always exists). Split at `p = 1000`:

* `H1` : primes `p ≤ 1000`, discharged by a finite table of exponents `x`
  (each prime in this range has a computationally checkable exponent;
  primality of the reversed power of a table entry is certifiable).
* `H2` : primes `p > 1000`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a085298_R1

/-- Table range: primes `p ≤ 1000` have a reversing exponent `x ≥ 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 1000 → ∃ x : ℕ, 1 ≤ x ∧
    (OMA.S_oeis_a085298.rev10 (p ^ x)).Prime

/-- Tail: every prime `p > 1000` has a reversing exponent `x ≥ 1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → ∃ x : ℕ, 1 ≤ x ∧
    (OMA.S_oeis_a085298.rev10 (p ^ x)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085298.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge p 1001 with hb | hb
  · exact h1 p hp (by omega)
  · exact h2 p hp (by omega)

end OMA.R_oeis_a085298_R1
