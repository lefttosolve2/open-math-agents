import Mathlib

/-!
# Product of the mirror cubic functional invariants

Charles F. Doran, Jordan Kostiuk and Fenglong You,
*Degenerations, fibrations and higher rank Landau-Ginzburg models*,
Proposition 3.2, equations (7) and (8).
https://arxiv.org/abs/2112.12891

The four rational functions are the functional invariants for the mirror
cubic fibrations in Section 3.1. On their common domain of definition,
the base identification (7) makes the product for the glued model and
the cubic surface equal to the product for the two pieces.
-/

namespace OMA.S_arxiv_2112_12891

theorem main :
  ∀ (x₀ y y₁ y₂ q₀ q₀₁ q₀₂ q₁ q₁₀ q₁₁ q₁₂ : ℂ)
    (hx : x₀ ≠ 0) (hy : y ≠ 0) (hy₂ : y₂ ≠ 0)
    (h₁ : 1 - y ≠ 0) (h₀ : 1 - q₀ / y ≠ 0)
    (hq₁₀ : q₁₀ = q₁) (hq₁₁ : q₁₁ = q₁) (hq₁₂ : q₁₂ = q₁)
    (hq₀₁ : q₀₁ = q₀) (hy₁ : y₁ = y) (hglue : q₀₂ / y₂ = y),
    (q₁ / (x₀ * (1 - y) * (1 - q₀ / y) ^ 3)) * (q₁₀ / x₀) =
      (q₁₁ / (x₀ * (1 - q₀₁ / y₁) ^ 3)) * (q₁₂ / (x₀ * (1 - q₀₂ / y₂))) := by
  sorry

end OMA.S_arxiv_2112_12891
