import Mathlib

/-!
# Largest primality-digit prime of fixed length

Source: https://oeis.org/A071060
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

OEIS A071060 chooses, for each `n`, the largest `n`-digit prime all of whose
decimal digits are themselves prime.  The conjecture recorded there is the
asymptotic equivalence

  `a(n) ~ floor((7/9) * 10^n)`.

The sequence is defined below as the maximum of the relevant finite set of
natural numbers.  Equivalence is stated using Mathlib's asymptotic
equivalence over the positive real line, matching the standard meaning of
`~` on positive integer sequences.
-/

namespace OMA.S_oeis_a071060

/-- Every decimal digit of `m` is prime. -/
def hasPrimeDigits (m : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 m, d.Prime

/-- `m` has exactly `n` decimal digits. -/
def hasNDigits (n m : ℕ) : Prop :=
  10 ^ (n - 1) ≤ m ∧ m < 10 ^ n

/-- The largest `n`-digit prime with only prime decimal digits. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | hasNDigits n m ∧ m.Prime ∧ hasPrimeDigits m}

/-- A071060: `a(n)` is asymptotic to `floor((7 / 9) * 10^n)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (⌊((7 : ℝ) / 9) * (10 : ℝ) ^ n⌋ : ℝ)) := by
  sorry

end OMA.S_oeis_a071060
