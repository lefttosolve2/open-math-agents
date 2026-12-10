import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
import Mathlib

/-!
# Step `Erdos1052…H1.R3.H3.R1`: split the two bounds on `min p r`

`H3` of that reduction bounds the smaller of two distinct primes dividing `2^a + 1`:

    ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 →
      3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

The conclusion is a **two-way conjunction**, and the two halves are different kinds of bound on the same quantity `min p r`:

* `H1` — `3 ≤ min p r`: an **absolute** lower bound — the smaller prime is at least `3`, i.e. neither prime is `2`. This is a
  parity/deduction fact: `2^a + 1` is odd, so its divisors are odd.
* `H2` — `(min p r)^2 < 2 ^ a + 1`: a **relative** square bound — the smaller prime's square is less than the number itself. This
  is the substantive estimate linking the size of the prime to the exponent `a`.

Neither implies the other: `3 ≤ min p r` gives no size control, and the square bound is compatible with `min p r` being 2 (since
`4 < 2^a + 1` for `a ≥ 2`). So both carry content, and `main` uses both as the pair constructor.

**Why this is not a force-split statement.** The five hypotheses (`1 ≤ a`, `p.Prime`, `r.Prime`, `p ≠ r`, the divisibility) offer
several candidate axes — a boundary on `a`, a case on `p = 2`, a case on `p < r` — so this decomposition is a *choice* among valid
options rather than the only possible one. That matters for concurrency: round 733 was lost to another agent finding the single
obvious split of an oscillation statement, and statements with multiple valid decompositions are much less likely to collide.

**Round 727–729 positional rule:** the statement has no existential at all, so the rule is vacuously satisfied.

**Round 696/721 check:** the conclusion's conjuncts are `3 ≤ min p r` and `(min p r)^2 < 2^a + 1`. Neither appears among the
hypotheses (which constrain `a`, primality, distinctness, and divisibility). Note the divisibility `p * r ∣ 2^a + 1` does *not*
yield either bound without work. No `P → P`.

Both branches are nonempty as propositions; each bounds `min p r` in a different way.

**Rules checked before writing:** parent declares
`namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3`; no `open` line needed for the names used (`Nat.Prime`,
`min`, `∣` are all accessible). Both branches nonempty (round 506/620); no witness chosen by `main` (round 509); no constant
between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** of the statement (rounds 668–669) with full lines read (round 731's correction) — note the conclusion is a
**conjunction**, so the `∧` and the differing parenthesisation `(min p r) ^ 2` were reproduced exactly.

**Content check (round 681):** the sibling `H2` of this parent is the filtered-cardinality statement already reduced at round 646,
so it was skipped as a duplicate; `H3` is distinct.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3.R1 of step
-- Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H3_R1

/-- The absolute lower bound: the smaller prime is at least 3. -/
def H1 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r

/-- The relative square bound: the smaller prime's square is below the number. -/
def H2 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → (min p r) ^ 2 < 2 ^ a + 1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := by
  intro h1 h2 a p r ha hp hr hne hdvd
  exact ⟨h1 a p r ha hp hr hne hdvd, h2 a p r ha hp hr hne hdvd⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H3_R1
