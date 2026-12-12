import Mathlib

/-!
# X is in bijection with X x {x}

The question asks (reading `≈` as 'there is a bijection') for a proof that `X ≈ X × {x}` for every set `X` and every object `x`.
Formalized here: for a type `X` and an element `x` of a type `Y`, there is an equivalence `X ≃ X × {x}`.

Source: https://math.stackexchange.com/questions/1050522
-/

namespace OMA.S_mse_1050522

theorem main : ∀ (X Y : Type) (x : Y), Nonempty (X ≃ X × ({x} : Set Y)) := by
  sorry

end OMA.S_mse_1050522
