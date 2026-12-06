import Mathlib

/-!
# If (x − 1) divides f(xⁿ), then (xⁿ − 1) divides f(xⁿ)

The question: if `f(x)` is a polynomial with `x − 1 ∣ f(xⁿ)`, prove `xⁿ − 1 ∣ f(xⁿ)`. Stated over any commutative ring, with `f(xⁿ)` as `f.comp (X ^ n)`. Evaluating at `1` gives `f(1) = 0`, so `f = (x − 1)g` and `f(xⁿ) = (xⁿ − 1)g(xⁿ)`.

Source: https://math.stackexchange.com/questions/2410940
-/

namespace OMA.S_mse_2410940

theorem main : ∀ (R : Type) [CommRing R] (f : Polynomial R) (n : ℕ), (Polynomial.X - 1) ∣ f.comp (Polynomial.X ^ n) → (Polynomial.X ^ n - 1) ∣ f.comp (Polynomial.X ^ n) := by
  sorry

end OMA.S_mse_2410940
