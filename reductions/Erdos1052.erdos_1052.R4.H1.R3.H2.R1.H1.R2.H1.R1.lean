import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2
import Mathlib

/-!
# Step `Erdos1052…H1.R2.H1.R1`: split at the threshold `card = 2`

`H1` of that reduction is the divisibility statement

    ∀ n, IsUnitaryPerfect n →
      6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

Let `c` denote the cardinality of the filtered set — the primes `p ≡ 2 (mod 3)` occurring to an odd power in `n`.
The exponent is `c - 2`, computed in `ℕ`, so the threshold `c = 2` is where the exponent stops vanishing.

* `H1` — `c < 2`, i.e. `c ∈ {0, 1}`. Then `c - 2 = 0` by truncated subtraction, so the divisor is `6^0 = 1`, and
  `1 ∣ n` holds outright. The branch is trivial in content but genuinely reached: the filter can be small, and the
  statement must cover it.
* `H2` — `2 ≤ c`. Now `c - 2 ≥ 0` is the **genuine exponent**, and `6^(c-2) ∣ n` is the substantive claim about
  the unitary-perfect structure of `n` — this is where the classification of primes `≡ 2 (mod 3)` to odd power is
  actually used.

The threshold `2` is forced by the statement (it is the constant subtracted from the cardinality), so this is not an
arbitrary cut. The two branches are exhaustive and decidable, the conclusion contains no existential constant, and
`main` is a plain case split closed with `Nat.le_of_not_lt` / `omega`.
-/

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H1.R1 of step
-- Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H1.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H1_R1

open Erdos1052

/-- The branch `c < 2`, where the exponent truncates to `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card < 2 →
      6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

/-- The branch `2 ≤ c`, where the exponent is genuine. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card →
      6 ^ ((n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card - 2) ∣ n

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 n huni
  by_cases h : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card < 2
  · exact h1 n huni h
  · exact h2 n huni (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R2_H1_R1
