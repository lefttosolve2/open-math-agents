import Mathlib

/-!
# If b ≡ c (mod m), then f(b) ≡ f(c) (mod m) for an integer polynomial f

The question: if `f(x) = aₙxⁿ + ⋯ + a₁x + a₀` has integer coefficients and `b ≡ c (mod m)`, prove `f(b) ≡ f(c) (mod m)`. `b − c` divides `f(b) − f(c)` (each `bᵏ − cᵏ` is divisible by `b − c`), and `m` divides `b − c`.

Source: https://math.stackexchange.com/questions/1832601
-/

namespace OMA.S_mse_1832601

theorem main : ∀ (f : Polynomial ℤ) (b c m : ℤ), b ≡ c [ZMOD m] → f.eval b ≡ f.eval c [ZMOD m] := by
  sorry

end OMA.S_mse_1832601
