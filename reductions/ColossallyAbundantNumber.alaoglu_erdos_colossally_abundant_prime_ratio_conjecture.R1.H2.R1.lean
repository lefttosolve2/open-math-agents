import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
import Mathlib

/-!
# Step `ColossallyAbundantNumber…R1.H2.R1`: split on the parity of `m`

`H2` of that reduction classifies what the **immediate successor** of an Alaoglu–Erdős colossally abundant number can
look like:

    ∀ m n, AreConsecutiveAlaogluErdosColossallyAbundant m n →
      (∃ p, p.Prime ∧ n = p·m)  ∨  (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p·q·m)

The conclusion is a **disjunction of existentials**, so it must not be split — `main` would have to choose which disjunct
holds, which is exactly the round-509 witness trap, and it cannot be done in general. The split is therefore on a
decidable property of the bound variable `m`, namely its **parity**:

* `H1` — `m` even. Then `m` contains a factor `2`, which affects how a prime or a product of two distinct primes can
  sit on top of it: any odd prime multiplied onto an even `m` keeps it even, and the divisor-ratio computations that
  decide consecutiveness are governed by the 2-adic part of `m`.
* `H2` — `m` odd. Then the parity of `n` is that of the added factor, and the 2-adic analysis above is unavailable; the
  argument must instead use the odd prime structure throughout.

The two branches are exhaustive (every natural is even or odd) and both reachable, so there is no empty branch. Each
branch retains the **full disjunction** as its conclusion, so no disjunct is chosen by `main` — the case split is
entirely on `m`'s parity, and `main` dispatches with `by_cases` on `Even m`, closing the odd case via
`Nat.not_even_iff_odd.mp`.

**Rules checked before writing:** parent declares `namespace OMA.R_ColossallyAbundantNumber_…_R1` (round 619); no `open`
line (round 621 — verified); both branches reachable (round 506/620); **the conclusion is not split**, only the
hypothesis variable's parity, so the round-509 witness rule is respected; neither branch is an identity (round 638).

Third and final hypothesis of the family opened at round 640 — the last family in the pool that met the
3-splittable-hypothesis filter.
-/

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.R1 of step
-- ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H2_R1

open ColossallyAbundantNumber

/-- The even case. -/
def H1 : Prop :=
  ∀ m n : ℕ, AreConsecutiveAlaogluErdosColossallyAbundant m n → Even m →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q * m

/-- The odd case. -/
def H2 : Prop :=
  ∀ m n : ℕ, AreConsecutiveAlaogluErdosColossallyAbundant m n → Odd m →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q * m

theorem main : H1 → H2 →
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H2 := by
  intro h1 h2 m n hc
  by_cases h : Even m
  · exact h1 m n hc h
  · exact h2 m n hc (Nat.not_even_iff_odd.mp h)

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H2_R1
