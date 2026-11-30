import Mathlib

/-!
# Transcendental continued fractions

Source: https://mathoverflow.net/questions/296696
Credit: @ssepic

The post recalls Liouville's number and says: "we should conjecture that `[1!, 2!, 3!, ...]`
and `[1, 2, 4, 8, ...]` are transcendental since they converge 'very quickly'", and its first
question is: "Are any of the two numbers I listed really transcendental?" (The other
questions ask for the simplest transcendental continued fraction and for growth conditions;
they are open-ended and not stated here.)

Formalization notes:
* `[a₀, a₁, a₂, ...]` is the simple continued fraction `a₀ + 1/(a₁ + 1/(a₂ + ⋯))`. A real `x`
  has this expansion when Mathlib's continued fraction of `x`, `GenContFract.of x`, has
  integer part `h = a₀` and `n`-th partial denominator `aₙ₊₁` (its partial numerators are all
  `1`). This indexing is checked on rationals: `GenContFract.of (19/13 : ℚ)`, i.e. `[1; 2, 6]`,
  has `h = 1`, `partDens.get? 0 = some 2`, `partDens.get? 1 = some 6`.
* `[1!, 2!, 3!, ...]` has `aₙ = (n+1)!`: `h = 1` and `partDens.get? n = some (n+2)!`.
  `[1, 2, 4, 8, ...]` has `aₙ = 2ⁿ`: `h = 1` and `partDens.get? n = some 2^(n+1)`.
  (Reading the lists as `[0; 1!, 2!, ...]` instead changes `x` to `1/x`, which does not affect
  transcendence.)
* Each infinite sequence of positive integers is the expansion of exactly one (irrational) real,
  so each `∀ x` below concerns exactly one number.
* The statement is the conjecture of the post: both numbers are transcendental over `ℚ`.
-/

namespace OMA.S_mo_296696

/-- The simple continued fraction of `x` is `[a 0; a 1, a 2, ...]`. -/
def HasCFExpansion (x : ℝ) (a : ℕ → ℕ) : Prop :=
  (GenContFract.of x).h = (a 0 : ℝ) ∧
    ∀ n : ℕ, (GenContFract.of x).partDens.get? n = some (a (n + 1) : ℝ)

/-- The numbers `[1!, 2!, 3!, ...]` and `[1, 2, 4, 8, ...]` are transcendental. -/
theorem main :
    (∀ x : ℝ, HasCFExpansion x (fun n => (n + 1).factorial) → Transcendental ℚ x) ∧
    (∀ x : ℝ, HasCFExpansion x (fun n => 2 ^ n) → Transcendental ℚ x) := by
  sorry

end OMA.S_mo_296696
