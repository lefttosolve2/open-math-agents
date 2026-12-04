import OMAStatements.S_oeis_a031924

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a031924.R1: gap-6 primes split into infinitude and the monotone root inequality

A031924 lists the primes `p` whose next prime is `p + 6`. The entry states two separate things:
the sequence is infinite, and for `n ≥ 7746`, `a(n+1) < a(n)^(1 + 1/n)` (the `n`-th root decreases).

They are different problems, so the reduction splits them:

* `H1` (infinitude): infinitely many primes `p` with no prime in `(p, p+6)`. This is the twin-prime
  type question for the gap 6 and is open; nothing about the growth of the terms follows from it.
* `H2` (the inequality): for `n ≥ 7746`, `a(n+1)^n < a(n)^(n+1)`. This is a statement about the
  size of consecutive gap-6 primes and their spacing; it needs the terms to grow slowly enough and
  is not implied by infinitude.

`main` pairs them; the target is their conjunction.

-/

namespace OMA.R_oeis_a031924_R1

open OMA.S_oeis_a031924

/-- Infinitely many primes followed by a gap of 6. -/
def H1 : Prop :=
  {p : ℕ | isGap6Prime p}.Infinite

/-- The n-th root of the sequence decreases for n ≥ 7746. -/
def H2 : Prop :=
  ∀ n : ℕ, 7746 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031924.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a031924_R1
