import OMAStatements.S_mo_449875

-- Reduction mo-449875.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_449875_R1

open OMA.S_mo_449875

def H1 : Prop := (∀ x, 0 ≤ p x)

def H2 : Prop := (∫ x, p x ∂volume = 1)

def H3 : Prop := (¬ DifferentiableAt ℝ p 0)

def H4 : Prop := (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, ((1 / 2 : ℝ) * deriv (deriv φ) x + b x * deriv φ x) * p x ∂volume = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_449875.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_449875_R1
