import Mathlib

/-!
# Continuous plus discontinuous is discontinuous

The question asks whether `f + g` can be continuous at `a` when `f` is continuous at `a` and `g` is not. It cannot.
Formalized here: `f + g` is not continuous at `a`.

Source: https://math.stackexchange.com/questions/1307113
-/

namespace OMA.S_mse_1307113

theorem main : ∀ (f g : ℝ → ℝ) (a : ℝ), ContinuousAt f a → ¬ ContinuousAt g a → ¬ ContinuousAt (fun x => f x + g x) a := by
  sorry

end OMA.S_mse_1307113
