import Mathlib

/-! Source: https://mathoverflow.net/questions/212117 -/

namespace OMA.S_mo_212117

open PowerSeries

noncomputable def D := PowerSeries.derivative ℝ

/-- In the requested order-two case, eliminate B and B' from the
equation for A = F B and its derivative, reducing B'' using B's
equation. The determinant condition gives an order-three polynomial
differential equation in F and the given polynomial coefficients. -/
theorem main :
    ∀ (p₂ p₁ p₀ q₂ q₁ q₀ : Polynomial ℝ) (A B F : ℝ⟦X⟧),
      B ≠ 0 → F * B = A →
      ((p₂ : ℝ⟦X⟧) * D (D A) + p₁ * D A + p₀ * A = 0) →
      ((q₂ : ℝ⟦X⟧) * D (D B) + q₁ * D B + q₀ * B = 0) →
      let a : ℝ⟦X⟧ := (q₂ : ℝ⟦X⟧) * (p₂ * D (D F) + p₁ * D F + p₀ * F) - p₂ * F * q₀
      let b : ℝ⟦X⟧ := (q₂ : ℝ⟦X⟧) * (2 * p₂ * D F + p₁ * F) - p₂ * F * q₁
      let c : ℝ⟦X⟧ := (q₂ : ℝ⟦X⟧) * D a - b * q₀
      let d : ℝ⟦X⟧ := (q₂ : ℝ⟦X⟧) * (a + D b) - b * q₁
      a * d - b * c = 0 := by sorry

end OMA.S_mo_212117
