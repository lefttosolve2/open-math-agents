import Mathlib

/-!
# (1, a, a²), (1, b, b²), (1, c, c²) are linearly independent for distinct a, b, c

The question: show that the vectors `(1, a, a²)`, `(1, b, b²)`, `(1, c, c²)` are linearly independent if `a, b, c` are pairwise distinct. Stated over `ℝ`. If `g₀v₀ + g₁v₁ + g₂v₂ = 0`, combining the three coordinate equations gives `g₀(a − b)(a − c) = 0`, `g₁(b − a)(b − c) = 0` and `g₂(c − a)(c − b) = 0`, so all `gᵢ = 0`.

Source: https://math.stackexchange.com/questions/1176745
-/

namespace OMA.S_mse_1176745

theorem main : ∀ a b c : ℝ, a ≠ b → a ≠ c → b ≠ c → LinearIndependent ℝ ![![1, a, a ^ 2], ![1, b, b ^ 2], ![1, c, c ^ 2]] := by
  sorry

end OMA.S_mse_1176745
