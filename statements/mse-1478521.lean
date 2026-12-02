import Mathlib

/-!
# A sequence in S converging to sup S

The question asks to prove that there is a sequence in `S` converging to `sup S`.
Formalized here for a nonempty, bounded-above set of reals.

Source: https://math.stackexchange.com/questions/1478521
-/

namespace OMA.S_mse_1478521

theorem main : ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ x : ℕ → ℝ, (∀ n, x n ∈ S) ∧ Filter.Tendsto x Filter.atTop (nhds (sSup S)) := by
  sorry

end OMA.S_mse_1478521
