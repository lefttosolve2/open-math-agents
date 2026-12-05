import Mathlib

/-!
# A271673: excursions on the 10-dimensional f.c.c. lattice satisfy an order-30 recurrence

Source: https://oeis.org/A271673
Credit: @jakobbb

`a(n)` is the number of walks in `ℤ^10` that start and end at the origin and use only steps
`s` with `s_1² + ⋯ + s_10² = 2`, i.e. steps with exactly two nonzero entries, each `±1`
(180 steps). The data begin 1, 0, 180, 5760, 355860, …

Conjecture (FORMULA line, Christoph Koutschan, Apr 12 2016): "a(n) conjecturally satisfies a
linear recurrence equation of order 30 with polynomial coefficients of degree 274".

Conventions:
* `step` is the finite set of the 180 allowed steps, as vectors `Fin 10 → ℤ`.
* A walk of length `n` is a function `Fin n → step`; `a n` counts those whose steps sum to `0`.
* "Order 30 with polynomial coefficients of degree 274" is read as: there are polynomials
  `p₀, …, p₃₀` over `ℚ`, each of degree at most 274, with `p₃₀ ≠ 0`, such that
  `∑_{i=0}^{30} pᵢ(n) · a(n+i) = 0` for every `n`. (The OEIS link gives the explicit recurrence;
  this states its existence with that order and degree bound.)
-/

namespace OMA.S_oeis_a271673

/-- The 180 f.c.c. steps in `ℤ^10`: two nonzero coordinates, each `±1`. -/
def step : Finset (Fin 10 → ℤ) :=
  (Finset.univ.image fun v : Fin 10 → Fin 3 => fun i => ((v i : ℕ) : ℤ) - 1).filter
    fun s => ∑ i, s i ^ 2 = 2

/-- A271673: the number of `n`-step walks with steps in `step` that return to the origin. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → step)).filter fun w => ∑ i, (w i : Fin 10 → ℤ) = 0).card

/-- Koutschan's conjecture: an order-30 recurrence with coefficients of degree ≤ 274. -/
theorem main :
    ∃ p : Fin 31 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 274) ∧ p (Fin.last 30) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin 31, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0 := by
  sorry

end OMA.S_oeis_a271673
