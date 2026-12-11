import Mathlib

/-!
# b*(b*a) = a = (a*b)*b forces * to be commutative

The question asks: on a nonempty set `X` with an operation `*` such that `(a*b)*b = b*(b*a) = a` for all `a, b`, prove that `*` is commutative.
Formalized here for any type `S` with a multiplication satisfying both identities (nonemptiness is not needed).

Source: https://math.stackexchange.com/questions/2211851
-/

namespace OMA.S_mse_2211851

theorem main : ∀ (S : Type) [Mul S], (∀ a b : S, b * (b * a) = a) → (∀ a b : S, (a * b) * b = a) → ∀ a b : S, a * b = b * a := by
  sorry

end OMA.S_mse_2211851
