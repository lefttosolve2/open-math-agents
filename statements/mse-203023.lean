import Mathlib

/-!
# A finite nonempty cancellative semigroup is a group

The question: prove that a finite semigroup in which both cancellation laws hold is a group. Stated for a nonempty finite semigroup with left and right cancellation: there is a two-sided identity `e` and every element has a two-sided inverse. Left multiplication by any `x` is injective, hence onto; with `ae = a` for a fixed `a`, cancellation gives `ex = x` and `xe = x` for all `x`, and `xb = e` gives `bx = e`.

Source: https://math.stackexchange.com/questions/203023
-/

namespace OMA.S_mse_203023

theorem main : ∀ (S : Type) [Semigroup S] [Finite S] [Nonempty S], (∀ a b c : S, a * b = a * c → b = c) → (∀ a b c : S, b * a = c * a → b = c) → ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧ ∀ a, ∃ b, a * b = e ∧ b * a = e := by
  sorry

end OMA.S_mse_203023
