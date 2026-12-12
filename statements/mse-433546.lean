import Mathlib

/-!
# A semigroup with a left identity and right inverses need not be a group

The question (Hungerford): is a semigroup with a left identity `e`, in which every element has a right inverse with respect to `e`, a group? No. On `Bool` with the product `x * y = y`, every element is a left identity and `a * true = true` for all `a`, so `e = true` has right inverses; but no element `u` is a two-sided identity, since `(!u) * u = u ≠ !u`.

Source: https://math.stackexchange.com/questions/433546
-/

namespace OMA.S_mse_433546

theorem main : ∃ (S : Type) (_ : Semigroup S) (e : S), (∀ a, e * a = a) ∧ (∀ a, ∃ b, a * b = e) ∧ ¬ ∃ u : S, ∀ a, u * a = a ∧ a * u = a := by
  sorry

end OMA.S_mse_433546
