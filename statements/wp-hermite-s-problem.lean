import Mathlib

/-!
# Hermite's problem

Source: https://en.wikipedia.org/wiki/Hermite%27s_problem (Wikipedia, CC BY-SA 4.0)
Credit: @trnorga

Hermite (1848) asked for a way of writing each real number as a sequence of natural numbers such
that the sequence is eventually periodic if and only if the number is a cubic irrational, and, more
generally: for each natural number `d`, is there a way of assigning a sequence of natural numbers to
each real number `x` that picks out when `x` is algebraic of degree `d`?

This file states the general form, exactly as the source states it.

Conventions, all as in the source:
* a sequence of natural numbers is a function `ℕ → ℕ` (the source: `a₀, a₁, a₂, …` natural
  numbers);
* eventually periodic means that there are natural numbers `N` and `p`, with `p` positive, such
  that for every `n ≥ N` one has `a (n + p) = a n`; this is rendered as
  `a (N + p + k) = a (N + k)` for all `k`;
* algebraic of degree `d` means algebraic over `ℚ` with minimal polynomial of degree `d`, the
  standard meaning of the degree of an algebraic number.

Note on the range of `d`: the source says for each natural number `d`, and the argument `d` is a
degree of an algebraic number, so `d ≥ 1` (no real number is algebraic of degree `0`); we state the
range `0 < d` accordingly.
-/

namespace OMA.S_wp_hermite_s_problem

/-- The sequence `a : ℕ → ℕ` is eventually periodic: there are `N` and a positive period `p` with
`a (N + p + k) = a (N + k)` for every `k`. -/
def EventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ k : ℕ, a (N + p + k) = a (N + k)

theorem main :
    ∀ d : ℕ, 0 < d → ∃ seq : ℝ → ℕ → ℕ,
      ∀ x : ℝ, EventuallyPeriodic (seq x) ↔ IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree = d := by
  sorry

end OMA.S_wp_hermite_s_problem
