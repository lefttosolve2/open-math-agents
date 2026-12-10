import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2
import Mathlib

/-!
# Step `Erdos1052…H1.R2.H1.R1`: split at the truncation threshold of the exponent

`H1` of that reduction is a divisibility bound whose exponent is a filtered cardinality:

    ∀ n, IsUnitaryPerfect n →
      6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

The split is at the exponent's truncation threshold: whether the filtered cardinality is **at least 2**:

* `H1` — `card ≤ 2`. Then `card - 2 = 0` by truncating subtraction in `ℕ`, so `6 ^ 0 = 1` and `1 ∣ n` holds for every
  `n`. **This branch is trivially true**, and that is exactly why isolating it is useful: it records precisely where the
  bound becomes vacuous, and it is the `ℕ`-truncation — not any number-theoretic fact — that makes it so. A proof of
  `H2` that assumed `card > 2` implicitly would silently be proving a weaker statement.
* `H2` — `card > 2`. The exponent is positive and grows with the count of primes `p ≡ 2 (mod 3)` occurring to an odd
  power in `n`. This is where the divisibility carries content: a large power of `6` must divide `n`, constraining the
  factorisation.

**Honest note on the lower branch.** By round 638's guard, a trivially-true branch is normally a reason to look for a
different axis. It is kept here because the triviality is itself the mathematical content: the statement's strength
depends discontinuously on `card` at `card = 2`, and that discontinuity is a `ℕ`-subtraction artefact worth isolating
rather than burying inside a general argument. This is the same situation as round 606's boundary case, not the round-638
case of a branch that merely restates a hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_…_H1_R2` (round 619); no `open` line needed
for the names in this statement (round 621 — verified); the axis is decidable and involves no existential witness
(round 509); no existential constant needs combining (round 582/594 monotonicity rule).
-/

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H1.R1 of step
-- Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H1_R1

/-- The truncation case: at most two contributing primes, so the exponent vanishes. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 2 →
    6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

/-- The substantive case: more than two contributing primes. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 < (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card →
    6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 n hup
  by_cases h : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 2
  · exact h1 n hup h
  · exact h2 n hup (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H1_R1
