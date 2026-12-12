import OMAStatements.S_oeis_a079665

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a079665.R1: the (b^s + 1)/(b^r + 1) criterion split into its two directions

A079665 records the triangular array of integers `(b^s + 1)/(b^r + 1)`. The entry states the
criterion, for `b ≥ 2` and `1 ≤ r < s`:

`(b^r + 1)` divides `(b^s + 1)` if and only if `2r < s`, `r` divides `s` when `s` is odd, and when
`s = k * 2^t` with `k` coprime to `2^t` the exponent `r` is `2^t * u` with `u` dividing `k`.

The two directions are separate pieces of work:

* `H1` (only if): divisibility forces the three arithmetic conditions. This is the hard direction:
  it constrains the 2-adic valuation of the factor `2r` against that of `s`.
* `H2` (if): the three conditions produce the divisibility, by factoring `b^s + 1` through the
  cyclotomic factorization of `b^s + 1` over `b^r + 1`.

`main` repacks the equivalence pointwise.
-/

namespace OMA.R_oeis_a079665_R1

open OMA.S_oeis_a079665

/-- Divisibility implies the three arithmetic conditions. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ s r : ℕ, 1 ≤ r → r < s → (b ^ r + 1) ∣ (b ^ s + 1) → 2 * r < s ∧ (s % 2 = 1 → r ∣ s) ∧ (∀ k t : ℕ, s = k * 2 ^ t → Nat.Coprime k (2 ^ t) → ∃ u : ℕ, r = 2 ^ t * u ∧ u ∣ k)

/-- The three arithmetic conditions imply divisibility. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ s r : ℕ, 1 ≤ r → r < s → 2 * r < s ∧ (s % 2 = 1 → r ∣ s) ∧ (∀ k t : ℕ, s = k * 2 ^ t → Nat.Coprime k (2 ^ t) → ∃ u : ℕ, r = 2 ^ t * u ∧ u ∣ k) → (b ^ r + 1) ∣ (b ^ s + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079665.main := by
  intro h1 h2 b hb s r hr hrs
  exact ⟨h1 b hb s r hr hrs, h2 b hb s r hr hrs⟩

end OMA.R_oeis_a079665_R1
