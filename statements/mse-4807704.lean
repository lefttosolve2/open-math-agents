import Mathlib

/-!
# f(A) intersect f(f^-1(B)) equals f(A) intersect B

The question asks whether `f(A) ∩ f(f⁻¹(B)) = f(A) ∩ B` for `f : X → Y`, `A ⊆ X`, `B ⊆ Y`.
Formalized here: the equality for sets.

Source: https://math.stackexchange.com/questions/4807704
-/

namespace OMA.S_mse_4807704

theorem main : ∀ (X Y : Type) (f : X → Y) (A : Set X) (B : Set Y), f '' A ∩ f '' (f ⁻¹' B) = f '' A ∩ B := by
  sorry

end OMA.S_mse_4807704
