import Mathlib

/-!
# If G and its complement are r-regular, the order is odd

The question asks to show that if a graph `G` and its complement are both `r`-regular, then the order of `G` is odd.
Formalized here for a simple graph on a finite nonempty vertex type.

Source: https://math.stackexchange.com/questions/1708665
-/

namespace OMA.S_mse_1708665

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ), G.IsRegularOfDegree r → Gᶜ.IsRegularOfDegree r → Odd (Fintype.card V) := by
  sorry

end OMA.S_mse_1708665
