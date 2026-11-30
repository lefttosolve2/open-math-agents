import Mathlib

/-!
# A multivariate Stein identity for positive smooth densities

https://mathoverflow.net/questions/278316
The answer uses the operator div(ρ g)/ρ for a positive density ρ. The
identity below applies to every strictly positive C¹ density on ℝᵈ,
and hence to mixtures of two nondegenerate Gaussian densities.
-/

open MeasureTheory

namespace OMA.S_mo_278316

noncomputable def divergence {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (fun y => g y i) x (Pi.single i 1)

noncomputable def stein {d : ℕ} (ρ : (Fin d → ℝ) → ℝ)
    (g : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  divergence (fun y => ρ y • g y) x / ρ x

theorem main : ∀ (d : ℕ) (ρ : (Fin d → ℝ) → ℝ)
    (g : (Fin d → ℝ) → (Fin d → ℝ)),
    (∀ x, 0 < ρ x) → ContDiff ℝ 1 ρ → ContDiff ℝ 1 g → HasCompactSupport g →
    Integrable (fun x => ρ x * stein ρ g x) ∧ (∫ x, ρ x * stein ρ g x) = 0 := by
  sorry

end OMA.S_mo_278316
