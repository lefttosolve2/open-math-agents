import Mathlib

/-!
# Intervals, finite sets, ℕ and ℝ \ ℕ are Borel sets

The question asks to show that the following are Borel sets: (a) an open interval `(a, b)`, (b) any finite set, (c) the set of natural numbers, (d) `ℝ \ ℕ`.
Formalized here: all four are measurable sets for the Borel sigma-algebra on `ℝ`.

Source: https://math.stackexchange.com/questions/223397
-/

namespace OMA.S_mse_223397

theorem main : (∀ a b : ℝ, MeasurableSet (Set.Ioo a b)) ∧ (∀ s : Set ℝ, s.Finite → MeasurableSet s) ∧
    MeasurableSet (Set.range (Nat.cast : ℕ → ℝ)) ∧ MeasurableSet (Set.range (Nat.cast : ℕ → ℝ))ᶜ := by
  sorry

end OMA.S_mse_223397
