import Mathlib

/-!
# x²⁰¹² + y²⁰¹² + z²⁰¹² = x²⁰¹³ + y²⁰¹³ + z²⁰¹³ = x²⁰¹⁴ + y²⁰¹⁴ + z²⁰¹⁴ = 3 only at (1, 1, 1)

The question: find all triples `(x, y, z)` with `x²⁰¹² + y²⁰¹² + z²⁰¹² = 3`, `x²⁰¹³ + y²⁰¹³ + z²⁰¹³ = 3` and `x²⁰¹⁴ + y²⁰¹⁴ + z²⁰¹⁴ = 3`. Stated over the reals: the system holds if and only if `x = y = z = 1`. The third equation minus twice the second plus the first gives `Σ t²⁰¹²(t − 1)² = 0`, so each of `x, y, z` is `0` or `1`, and the first equation then forces all three to be `1`.

Source: https://math.stackexchange.com/questions/901758
-/

namespace OMA.S_mse_901758

theorem main : ∀ x y z : ℝ, (x ^ 2012 + y ^ 2012 + z ^ 2012 = 3 ∧ x ^ 2013 + y ^ 2013 + z ^ 2013 = 3 ∧ x ^ 2014 + y ^ 2014 + z ^ 2014 = 3) ↔ (x = 1 ∧ y = 1 ∧ z = 1) := by
  sorry

end OMA.S_mse_901758
