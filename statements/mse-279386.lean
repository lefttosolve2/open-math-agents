import Mathlib

/-!
# f : S → S is bijective iff fg = f and hf = f each have a unique solution

The question: prove or disprove that `f : S → S`, `S` nonempty, is bijective if and only if there are unique `g, h : S → S` with `f ∘ g = f` and `h ∘ f = f`. It is true. `g = id` and `h = id` always solve the equations. If `f a = f b` with `a ≠ b`, the map sending `a` to `b` and fixing the rest is a second `g`; if `c` is not a value of `f`, the map sending `c` to some value `f s` and fixing the rest is a second `h`.

Source: https://math.stackexchange.com/questions/279386
-/

namespace OMA.S_mse_279386

theorem main : ∀ (S : Type) [Nonempty S] (f : S → S), Function.Bijective f ↔ (∃! g : S → S, f ∘ g = f) ∧ (∃! h : S → S, h ∘ f = f) := by
  sorry

end OMA.S_mse_279386
