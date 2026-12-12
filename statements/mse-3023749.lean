import Mathlib

/-!
# ℤ[x] → ℤ[x]/(2) × ℤ[x]/(x) is not surjective

The question: show that the natural map `ℤ[x] → ℤ[x]/(2) × ℤ[x]/(x)` is not surjective. A preimage `p` of `(0, 1)` would satisfy `2 ∣ p` and `x ∣ p − 1`; evaluating at `0`, `p(0)` would be even and equal to `1`.

Source: https://math.stackexchange.com/questions/3023749
-/

namespace OMA.S_mse_3023749

theorem main : ¬ Function.Surjective (fun p : Polynomial ℤ => (Ideal.Quotient.mk (Ideal.span {(2 : Polynomial ℤ)}) p, Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ)}) p)) := by
  sorry

end OMA.S_mse_3023749
