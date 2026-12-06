import Mathlib
/-! # Solve 4th order ODE with variable coefficients
https://mathoverflow.net/questions/283297 -/
namespace OMA.S_mo_283297
abbrev E := Fin 4 → ℝ
noncomputable def field (η α μ t : ℝ) : E →L[ℝ] E :=
  let p := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  ContinuousLinearMap.pi ![p 1, p 2, p 3,
    ((1-t^2)/(2*η) + α*(1-t)/η) • p 2 + (-t/η-α/η) • p 1 + (μ/η) • p 0]
def Sol (η α μ : ℝ) (z : ℝ → E) := ∀ t ∈ Set.Icc (0:ℝ) 1,
  HasDerivWithinAt z (field η α μ t (z t)) (Set.Icc 0 1) t

theorem main : ∀ (η α μ : ℝ), η ≠ 0 → ∀ v w : ℝ → E,
  Sol η α μ v → v 0 = ![0,0,1,0] → Sol η α μ w → w 0 = ![0,0,0,1] →
  ((∃ z, Sol η α μ z ∧ z 0 0 = 0 ∧ z 0 1 = 0 ∧ z 1 2 = 0 ∧ z 1 3 = 0 ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, z t ≠ 0) ↔ v 1 2*w 1 3-v 1 3*w 1 2 = 0) := by sorry
end OMA.S_mo_283297
