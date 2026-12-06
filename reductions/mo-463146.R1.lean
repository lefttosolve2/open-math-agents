import OMAStatements.S_mo_463146

-- Reduction mo-463146.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_463146_R1

open OMA.S_mo_463146

def H1 : Prop := (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (dX dW R : ℝ → E) (σ C : ℝ), 0 < σ → 0 ≤ C →
      (∀ h ∈ Set.Ioo (0:ℝ) 1, dX h = σ • dW h + R h ∧
        ‖dW h‖ = Real.sqrt h ∧ ‖R h‖ ≤ C*h) →
      ∀ K : ℝ, ∃ h ∈ Set.Ioo (0:ℝ) 1, K < ‖dX h‖/h)

def H2 : Prop := (∀ (p m v f : ℝ → ℝ) (θ D : ℝ), Differentiable ℝ p → Differentiable ℝ m →
      (∀ x, θ*p x*(m x-x) = D*deriv p x) →
      (∀ x, p x*f x = deriv (fun u ↦ θ*p u*(v u+m u*(m u-u)) -
        D*deriv (fun s ↦ p s*m s) u) x) →
      ∀ x, p x*f x = deriv (fun u ↦ θ*p u*v u-D*p u*deriv m u) x)

def H3 : Prop := stationaryDensity (1/5) 1 2

def H4 : Prop := stationaryDensity (12/35) (4/7) 1 ∧ (∀ v : ℝ≥0, v ≠ 0 → ∀ x,
      (∀ y, density v x y = gaussianPDFReal 0 5 x * gaussianPDFReal (phi x) v y) ∧
      (∫ y, density v x y) = gaussianPDFReal 0 5 x ∧
      (∫ y, y ∂gaussianReal (phi x) v) = phi x) ∧ (∀ x, conditionalDrift (1/5) 1 2 x = x/5 ∧
      conditionalDrift (12/35) (4/7) 1 x = 6*x/35 ∧ proposed x = -6*x/25)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_463146.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_463146_R1
