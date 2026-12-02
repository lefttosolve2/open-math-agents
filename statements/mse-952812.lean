import Mathlib

/-!
# If n | (x - a) and n | f(x) then n | f(a)

The question asks for a proof that if `n ∣ x - a` and `n ∣ f(x)` for an integer polynomial `f`, then `n ∣ f(a)`.
Formalized here: for `f : ℤ[X]` and integers `n x a`, `n ∣ x - a → n ∣ f.eval x → n ∣ f.eval a`.

Source: https://math.stackexchange.com/questions/952812
-/

namespace OMA.S_mse_952812

theorem main : ∀ (f : Polynomial ℤ) (n x a : ℤ), n ∣ x - a → n ∣ f.eval x → n ∣ f.eval a := by
  sorry

end OMA.S_mse_952812
