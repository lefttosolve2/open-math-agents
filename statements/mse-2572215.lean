import Mathlib

/-!
# The Schröder-Bernstein theorem

The question asks for help proving the Schröder-Bernstein theorem: injections `A → B` and `B → A` give a
bijection between `A` and `B`.
Formalized here: for injective `f : α → β` and `g : β → α` there is a bijection `α → β`.

Source: https://math.stackexchange.com/questions/2572215
-/

namespace OMA.S_mse_2572215

theorem main : ∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
    ∃ h : α → β, Function.Bijective h := by
  sorry

end OMA.S_mse_2572215
