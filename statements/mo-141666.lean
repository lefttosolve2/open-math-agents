import Mathlib

/-!
# Double zeros of f(x) f(x+2), f(x) = sin(pi (Gamma(x)+1) / floor(x))
Source: https://mathoverflow.net/questions/141666

The asker defines `f x = sin (pi * (Gamma x + 1) / floor x)` and `t x = f x * f (x + 2)`
and asks (Q1) whether the smaller twin prime is a double zero of `t`, "possibly with some
relaxations of the definition", noting that the derivative of the floor function at integers
complicates things.  Because of the floor, `t` jumps at every integer, so a two-sided double
zero cannot be meant; the natural relaxation is a one-sided one.

Claim.  For every integer `n >= 2`: `t n = 0` and `t x = O((x - n)^2)` as `x -> n` from the
right if and only if `n` and `n + 2` are both prime.  (So the smaller twin primes are exactly
the right-sided double zeros at integers; if only one of `n`, `n+2` is prime, then `t` has only
a simple right-sided zero or no zero.)
-/

namespace OMA.S_mo_141666

/-- The function `f` of the question. -/
noncomputable def f (x : ℝ) : ℝ := Real.sin (Real.pi * (Real.Gamma x + 1) / (⌊x⌋ : ℝ))

/-- The function `t x = f x * f (x + 2)` of the question. -/
noncomputable def t (x : ℝ) : ℝ := f x * f (x + 2)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((t n = 0 ∧ ∃ C δ : ℝ, 0 < δ ∧ ∀ x : ℝ, (n : ℝ) < x → x < n + δ →
        |t x| ≤ C * (x - n) ^ 2) ↔ (n.Prime ∧ (n + 2).Prime)) := by
  sorry

end OMA.S_mo_141666
