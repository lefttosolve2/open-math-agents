import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# To determine if a 2 variable symmetric function is addition formula of one variable function or not?

Source: https://mathoverflow.net/questions/230176 (2016).
Credit: @yhay81

The question asks for a criterion deciding when a symmetric function `U(p, q)` is the addition
formula `f(x + y) = U(f(x), f(y))` of some one-variable function `f`. As its example, the asker
considers `U(p, q) = pq(p + q)`, that is `f(x + y) = f(x) f(y) (f(x) + f(y))`, and concludes
that it cannot be an addition formula.

That example is stated here precisely, for all functions `f : ℝ → ℝ` with no regularity
assumption: `f` satisfies `f(x + y) = f(x) f(y) (f(x) + f(y))` for all real `x, y` if and only if
`f` is constant with value `0`, `√2/2` or `-√2/2`. So only constant functions have this
addition formula.

Not stated here: the general criterion the question asks for (the answers point to
Weierstrass's theorem on algebraic addition theorems for meromorphic functions).
-/

namespace OMA.S_mo_230176

/-- The solutions of `f(x + y) = f(x) f(y) (f(x) + f(y))` are the constants `0` and `±√2/2`. -/
theorem main :
    ∀ f : ℝ → ℝ, (∀ x y : ℝ, f (x + y) = f x * f y * (f x + f y)) ↔
      ∃ c : ℝ, (c = 0 ∨ c = Real.sqrt 2 / 2 ∨ c = -(Real.sqrt 2 / 2)) ∧ ∀ x : ℝ, f x = c := by
  sorry

end OMA.S_mo_230176
