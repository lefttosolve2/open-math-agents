import OMAStatements.S_oeis_a213896

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a213896.R1: the fixed-point criterion split into its two directions

A213896: for `n ≥ 2`, `h n` is the least number `m ≥ 1` of sevens such that the simple continued
fraction of `n * [n, 7, ..., 7, n]` has equal first and last entries, and the entry lists the fixed
points `h p = p`. The conjecture (stated here for primes `p`) is that `p` is a fixed point exactly
when `p` divides some term of every sequence with `f(n+2) = 7 f(n+1) + f(n)` and positive initial
values — the analogue of the Fibonacci entry-point characterization.

* `H1` (fixed point implies universal divisibility): membership gives the entry-point property for
  every pair of initial values.
* `H2` (universal divisibility implies fixed point): the entry-point property forces `h p = p`.

`main` repacks the equivalence pointwise.
-/

namespace OMA.R_oeis_a213896_R1

open OMA.S_oeis_a213896

/-- A fixed point divides a term of every such recurrence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → IsTerm p → ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n

/-- Universal divisibility forces the fixed point. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) → IsTerm p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213896.main := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, h2 p hp⟩

end OMA.R_oeis_a213896_R1
