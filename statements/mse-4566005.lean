import Mathlib

/-!
# If Σ aₖ converges absolutely, then Σ aₖ³ converges absolutely

The question: show that if `Σ_{k=1}^∞ aₖ` converges absolutely, then `Σ_{k=1}^∞ aₖ³` converges absolutely. Sequences are indexed from `0`. With `S = Σ |aⱼ|`, each `|aₖ| ≤ S`, so `|aₖ³| = |aₖ|²|aₖ| ≤ S²|aₖ|`, and the comparison test applies.

Source: https://math.stackexchange.com/questions/4566005
-/

namespace OMA.S_mse_4566005

theorem main : ∀ a : ℕ → ℝ, Summable (fun k => |a k|) → Summable (fun k => |a k ^ 3|) := by
  sorry

end OMA.S_mse_4566005
