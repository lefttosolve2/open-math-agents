import Mathlib

/-!
# Christoffel symbols in an orthonormal frame

Source: https://mathoverflow.net/questions/16477

We work pointwise in a frame. The arrays are the lowered connection
coefficients, lowered bracket coefficients, and derivatives of metric
coefficients in the frame directions, respectively. Torsion freeness and
metric compatibility give the general formula. In an orthonormal frame
the metric coefficients are constant, so their derivatives vanish.
-/

namespace OMA.S_mo_16477

theorem main : ∀ (n : ℕ) (Γ C D : Fin n → Fin n → Fin n → ℝ),
    (∀ i j k, C i j k = -C j i k) →
    (∀ i j k, Γ i j k - Γ j i k = C i j k) →
    (∀ i j k, Γ i j k + Γ i k j = D i j k) →
    (∀ i j k, 2 * Γ i j k =
      D i j k + D j k i - D k i j + C i j k - C i k j - C j k i) ∧
    ((∀ i j k, D i j k = 0) →
      ∀ i j k, Γ i j k = (C i j k - C i k j - C j k i) / 2) := by
  sorry

end OMA.S_mo_16477
