import Mathlib

/-!
# A107342: terminal digit and digit-four density

Source: https://oeis.org/A107342

A107342 lists the semiprimes all of whose decimal digits are `4`, `6`, or `9`.
The entry conjectures that, among these semiprimes, the subset ending in `9`
and having either `3 * k + 1` or `3 * k + 2` occurrences of the digit `4`
has asymptotic density one.

The filter below uses intervals `[1, N]`, so this is the usual natural
asymptotic density of a subset of the listed sequence.
-/

namespace OMA.S_oeis_a107342

/-- A natural number is a semiprime when it is the product of two primes,
with the two factors counted with multiplicity. -/
def IsSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- Every decimal digit of `n` is one of `4`, `6`, or `9`. -/
def HasOnlySemiprimeDigits (n : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9

/-- The terms of A107342. -/
def IsA107342Term (n : ℕ) : Prop :=
  IsSemiprime n ∧ HasOnlySemiprimeDigits n

/-- The number of occurrences of the digit `4` in the decimal expansion of `n`. -/
def digitFourCount (n : ℕ) : ℕ :=
  (Nat.digits 10 n).count 4

/-- The properties conjectured to hold for almost all terms of A107342. -/
def HasAlmostAllTerminalDigits (n : ℕ) : Prop :=
  n % 10 = 9 ∧
    ∃ k : ℕ, digitFourCount n = 3 * k + 1 ∨ digitFourCount n = 3 * k + 2

/-- Relative density, among A107342 terms up to `N`, of those satisfying the
terminal-digit and digit-four conditions. -/
noncomputable def relativeDensity (N : ℕ) : ℝ :=
  by
    classical
    exact
      (((Finset.Icc 1 N).filter fun n =>
          IsA107342Term n ∧ HasAlmostAllTerminalDigits n).card : ℝ) /
        (((Finset.Icc 1 N).filter IsA107342Term).card : ℝ)

/-- Almost all terms of A107342 end in `9` and have `3k+1` or `3k+2`
occurrences of the digit `4`. -/
theorem main : Filter.Tendsto relativeDensity Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a107342
