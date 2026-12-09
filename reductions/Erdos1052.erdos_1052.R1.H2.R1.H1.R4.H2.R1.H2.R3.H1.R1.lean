import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R3
import Mathlib

/-!
# Step `Erdos1052…H2.R3.H1.R1`: split on the `p ≡ 3 (mod 4)` count vanishing

`H1` of that reduction is the counting inequality

    ∀ n, IsUnitaryPerfect n →
      #(p | p ≠ 2 ∧ factorization p = 1 ∧ p % 4 = 3)  +  #(primeFactors n \ {2})  ≤  factorization 2 n + 1

Write `X` for the first filtered set (odd primes `≡ 3 (mod 4)` occurring once) and `Y` for the odd prime factors
with the `2` removed. The split is by whether `X` is **empty**, i.e. by the vanishing of the first summand:

* `H1` — `X.card = 0`: the left side collapses to `Y.card`, so the claim becomes `#(odd prime factors) ≤ v₂(n) + 1`.
  This is the case in which `n` has no prime `≡ 3 (mod 4)` to odd-ish power in the relevant sense, and the bound is
  purely about the odd part versus the `2`-adic valuation.
* `H2` — `X.card ≠ 0`, hence `1 ≤ X.card`: the full sum must be bounded, and the `X`-contribution genuinely enters.
  This is the substantive branch, where the constraint on primes `≡ 3 (mod 4)` is used together with the odd-part
  count.

The two branches are exhaustive and decidable, and they differ in whether the `X` term is present at all — not merely
in its size. The conclusion has no existential constant, so `main` is a plain case split, and in the `X`-empty branch
it uses `Nat.zero_add` to see that the sum reduces to `Y.card`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R3.H1.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R3_H1_R1

open Erdos1052

/-- The branch where no prime `≡ 3 (mod 4)` of the filtered shape occurs. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card = 0 →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card +
        (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- The branch where at least one such prime occurs. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card ≠ 0 →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card +
        (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R3.H1 := by
  intro h1 h2 n huni
  by_cases h : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card = 0
  · exact h1 n huni h
  · exact h2 n huni h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R3_H1_R1
