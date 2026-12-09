import Mathlib

/-!
# Are we better in computing integrals than mathematicians of 19th century?

Source: https://mathoverflow.net/questions/332387 (Daniil Rudenko, 2019; CC BY-SA).
Credit: @itsreiji

The source is a discussion question: it lists three ways in which algebraic
geometry (motives, Hodge theory) organizes the computation of integrals, and
asks ("I would like to know about other general approaches to computing
integrals and see more explicit examples of those") for more examples.  By
"computing" the author means restricting significantly the set of functions
that contain the answer.  The question has no answers on MathOverflow; it asks
for a survey, so there is no single proposition to state as its answer.  What
is formalized here are the two concrete mathematical claims that the text
actually names, in the order of the source:

1. *Abelian integrals.*  For a polynomial relation `P(x, y) = 0` and a rational
   function `R(x, y)`, the integral `∫ R(x, y) dx` is governed by the genus of
   the normalization of the curve: if `g = 0` this leads to the Ostrogradsky
   method and Euler substitutions.  A genus-0 curve is birational to the line,
   so the integral becomes an integral of a rational function of one variable,
   and the `g = 0` content is the classical fact that every rational function
   over `ℂ` has an elementary antiderivative: a rational part plus a
   `ℂ`-linear combination of logarithms of linear factors (Hermite/Ostrogradsky
   reduction).  Clause (1) below states exactly that: for `P, Q ∈ ℂ[x]`,
   `Q ≠ 0`, there are `p, s ∈ ℂ[x]`, `s ≠ 0`, and finitely many coefficients
   `cᵢ` at distinct poles `rᵢ` with
   `d/dx (p/s) = P/Q - ∑ᵢ cᵢ/(x - rᵢ)`
   at every `x` where `Q`, `s` and the `x - rᵢ` are nonzero.  The reduction from
   an arbitrary genus-0 curve to the rational case (its function field is
   `ℂ(t)`) is not formalized.

2. *Mixed Tate motives unramified over `ℤ`.*  The integral
   `∫_{0 ≤ x ≤ y ≤ 1} dx/(1-x) · dy/y` is a period of a mixed Tate motive,
   and by a theorem of Francis Brown it is a rational linear combination of
   multiple zeta values.  Here it is exactly one multiple zeta value: the
   iterated integral equals `ζ(2) = ∑_{n ≥ 1} 1/n²`.  That is clause (2)
   below: the double integral is the iterated integral
   `∫_0^1 (∫_0^y dx/(1-x)) dy/y`, split at the endpoint `y = 1` where it
   converges only improperly, and `ζ(2)` is the absolutely convergent series
   `∑ 1/(n+1)²`.

The third example (general mixed Tate motives: periods should be rational
combinations of multiple polylogarithms, in particular volumes of hyperbolic
polytopes) is explicitly conjectural in the source (Goncharov's conjectures),
so it is not encoded.

Reading choices: `ℂ` is the base field for the Abelian integrals, as in the
source's `P(x, y) = 0`; the interval integrals are Mathlib's `intervalIntegral`;
the region `0 ≤ x ≤ y ≤ 1` is the iterated integral with `x` inner.
-/

namespace OMA.S_mo_332387

open scoped BigOperators

/-- The inner integral `∫_0^y dx/(1-x)` of the source's double integral. -/
noncomputable def mzvInner (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, (1 - x)⁻¹

/-- The iterated integral `∫_{0 ≤ x ≤ y ≤ 1} dx/(1-x) · dy/y` of the source, as
`∫_0^1 (∫_0^y dx/(1-x)) dy/y`: the outer integral is only improper at `y = 1`, so it
is stated as the sum of the integrals over `[0, 1/2]` and `[1/2, 1]`. -/
noncomputable def mzvExample : ℝ :=
  (∫ y in (0 : ℝ)..(1 / 2), mzvInner y / y) + (∫ y in (1 / 2 : ℝ)..1, mzvInner y / y)

/-- `ζ(2)` as the series `∑_{n ≥ 1} 1/n² = ∑_{n ≥ 0} 1/(n+1)²`. -/
noncomputable def zetaTwo : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

theorem main :
    (∀ P Q : Polynomial ℂ, Q ≠ 0 →
      ∃ (p s : Polynomial ℂ) (n : ℕ) (c r : Fin n → ℂ), s ≠ 0 ∧
        (∀ i j : Fin n, i ≠ j → r i ≠ r j) ∧
        ∀ x : ℂ, Q.eval x ≠ 0 → s.eval x ≠ 0 → (∀ i : Fin n, x ≠ r i) →
          HasDerivAt (fun z : ℂ => p.eval z / s.eval z)
            (P.eval x / Q.eval x - ∑ i, c i / (x - r i)) x) ∧
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ∧
    mzvExample = zetaTwo := by
  sorry

end OMA.S_mo_332387
