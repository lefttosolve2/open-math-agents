import Mathlib

/-!
# If x + 1/x = (1 + √5)/2, then x²⁰⁰⁰ + x⁻²⁰⁰⁰ = 2

The question: given `x + x⁻¹ = (1 + √5)/2`, find `x²⁰⁰⁰ + x⁻²⁰⁰⁰`. Since `(1 + √5)/2 < 2`, no real `x` satisfies the equation, so `x` is read as a nonzero complex number. The value is `2`: with `t = (1 + √5)/2` one has `t² − t − 1 = 0`, so `x⁴ − x³ + x² − x + 1 = x²(t² − t − 1) = 0`, hence `x⁵ = −1`, `x²⁰⁰⁰ = 1` and `x⁻²⁰⁰⁰ = 1`.

Source: https://math.stackexchange.com/questions/416422
-/

namespace OMA.S_mse_416422

theorem main : ∀ x : ℂ, x ≠ 0 → x + x⁻¹ = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) → x ^ 2000 + x ^ (-2000 : ℤ) = 2 := by
  sorry

end OMA.S_mse_416422
