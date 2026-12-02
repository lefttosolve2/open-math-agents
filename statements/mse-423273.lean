import Mathlib

/-!
# f(g(x)) = x for an inverse function g of f

The question asks for a proof that if `g` is the inverse function of `f`, then `f(g(x)) = x`.
Formalized here: for a bijection `f : α ≃ β` with inverse `f.symm`, `f (f.symm y) = y`.

Source: https://math.stackexchange.com/questions/423273
-/

namespace OMA.S_mse_423273

theorem main : ∀ (α β : Type) (f : α ≃ β) (y : β), f (f.symm y) = y := by
  sorry

end OMA.S_mse_423273
