import Mathlib

/-!
# A sequence in E converging to sup E

The question asks to show that if `E` is bounded above then some sequence `(a_n)` in `E` converges to `sup E`.
Formalized here: for a nonempty set of reals that is bounded above.

Source: https://math.stackexchange.com/questions/1733683
-/

namespace OMA.S_mse_1733683

theorem main : ∀ E : Set ℝ, E.Nonempty → BddAbove E → ∃ a : ℕ → ℝ, (∀ n, a n ∈ E) ∧ Filter.Tendsto a Filter.atTop (nhds (sSup E)) := by
  sorry

end OMA.S_mse_1733683
