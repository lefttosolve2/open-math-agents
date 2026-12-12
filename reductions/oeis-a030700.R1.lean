import OMAStatements.S_oeis_a030700

-- Reduction oeis-a030700.R1 of A030700: Decimal expansion of 3^n contains no zeros (probably finite).
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The last term and the completeness of A030700, separated

A030700 lists the `n` with `IsTerm n`, i.e. `0 ∉ Nat.digits 10 (3 ^ n)`. The pinned statement
(`OMA.S_oeis_a030700.main`) is the conjunction of

* `H1` — `68` is such an exponent, and
* `H2` — every such exponent is at most `68`.

The two halves are logically independent and of very different difficulty:

* `H1` is a finite statement about a single number (`3 ^ 68` has 33 digits), decidable by
  computation; it is not implied by any bound on the other exponents.
* `H2` is the actual conjecture of the entry: that no `n > 68` keeps the decimal expansion of
  `3 ^ n` free of zeros. It only bounds exponents where the value happens to have no zero, so it
  says nothing about `68` itself.

Splitting them turns the computational part into a step that can be closed immediately, and leaves
the open unbounded question as its own step.
-/

namespace OMA.R_oeis_a030700_R1

open OMA.S_oeis_a030700

/-- `68` is an exponent `n` for which `3 ^ n` has no zero digit. -/
def H1 : Prop :=
  IsTerm 68

/-- No exponent beyond `68` gives a power of `3` without a zero digit. -/
def H2 : Prop :=
  ∀ n : ℕ, IsTerm n → n ≤ 68

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030700.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a030700_R1
