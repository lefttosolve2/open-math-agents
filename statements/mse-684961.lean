import Mathlib

/-!
# (A symmetric difference B) intersect C = (C minus A) symmetric difference (C minus B)

The question asks for the missing set in `(A Δ B) ∩ C = (C \ A) Δ ???`.
Formalized here: the answer `C \ B`: `(A Δ B) ∩ C = (C \ A) Δ (C \ B)`.

Source: https://math.stackexchange.com/questions/684961
-/

namespace OMA.S_mse_684961

theorem main : ∀ (α : Type) (A B C : Set α), symmDiff A B ∩ C = symmDiff (C \ A) (C \ B) := by
  sorry

end OMA.S_mse_684961
