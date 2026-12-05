import Mathlib

/-!
# |sin x| + |sin(x − 1)| ≥ sin 1

The question asks to prove that `|sin x| + |sin(x − 1)| ≥ sin 1`.
Formalized here for every real `x`.

Source: https://math.stackexchange.com/questions/59623
-/

namespace OMA.S_mse_59623

theorem main : ∀ x : ℝ, |Real.sin x| + |Real.sin (x - 1)| ≥ Real.sin 1 := by
  sorry

end OMA.S_mse_59623
