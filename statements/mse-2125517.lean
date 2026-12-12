import Mathlib

/-!
# Discrete intermediate value theorem

The question concerns the discrete intermediate value theorem: for integers `a < b` and `f` from the integers in `[a, b]` to `ℤ` with `|f(i+1) - f(i)| ≤ 1` for `a ≤ i < b`, every integer between `f(a)` and `f(b)` is a value of `f` on `[a, b]`.
Formalized here for `f : ℤ → ℤ`, in the form: if `f(a) ≤ c ≤ f(b)` then `f(n) = c` for some `n ∈ [a, b]`.

Source: https://math.stackexchange.com/questions/2125517
-/

namespace OMA.S_mse_2125517

theorem main : ∀ (a b : ℤ) (f : ℤ → ℤ), a < b → (∀ i, a ≤ i → i < b → |f (i + 1) - f i| ≤ 1) → ∀ c : ℤ, f a ≤ c → c ≤ f b → ∃ n, a ≤ n ∧ n ≤ b ∧ f n = c := by
  sorry

end OMA.S_mse_2125517
