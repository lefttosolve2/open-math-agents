import Mathlib

/-!
# cos(arcsin(cos θ)) = |sin θ|

The question: why does an absolute value appear in `cos(arcsin(cos θ)) = |sin θ|` (asked for `−π/2 ≤ θ ≤ π/2`)? The identity holds for every real `θ`, which is what is stated: `cos(arcsin t) = √(1 − t²)`, and `√(1 − cos²θ) = √(sin²θ) = |sin θ|`.

Source: https://math.stackexchange.com/questions/1312145
-/

namespace OMA.S_mse_1312145

theorem main : ∀ θ : ℝ, Real.cos (Real.arcsin (Real.cos θ)) = |Real.sin θ| := by
  sorry

end OMA.S_mse_1312145
