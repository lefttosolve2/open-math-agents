import OMAStatements.S_oeis_a237453

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237453.R1: primes p < n with p*n + pi(p) prime: positivity, the value-one exception, and the small witness

A237453 counts the primes `p < n` with `p n + π(p)` prime.  The entry states part (i) as three
claims (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: the count is positive for every `n > 4`.
* `H2`: the count is never `1` for `n > 144`.
* `H3`: every `n > 0` has a witness `p < sqrt(2n) log(5n)`.

`H3` is a quantitative form of existence: it bounds where the witness sits, which neither `H1` nor
`H2` does, and `H2` excludes the unique-witness tail, which `H1` allows.
-/

namespace OMA.R_oeis_a237453_R1

open OMA.S_oeis_a237453

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 144 < n → a n ≠ 1)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧
      (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧
        (p * n + Nat.primeCounting p).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237453.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237453_R1
