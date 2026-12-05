import Mathlib
/-! # Affine transformations and geodesics deviation
https://mathoverflow.net/questions/290213

Test the claimed converse on the standard flat plane. Geodesics have zero
ordinary acceleration, the deviation field is the parameter derivative of a
geodesic variation, and the affine equation on constant directions is the
vanishing of every mixed directional second derivative (curvature is zero).
-/
namespace OMA.S_mo_290213
abbrev P := ℝ × ℝ
theorem main : ∀ (F : ℝ → ℝ → P) (X : P → P),
    ContDiff ℝ ⊤ (Function.uncurry F) → ContDiff ℝ ⊤ X →
    (∀ s t, deriv (deriv (F s)) t = 0) →
    (∀ t, deriv (fun s => F s t) 0 = X (F 0 t)) →
    ∀ p u v : P, deriv (fun a : ℝ => deriv (fun b : ℝ => X (p + a • u + b • v)) 0) 0 = 0 := by sorry
end OMA.S_mo_290213
