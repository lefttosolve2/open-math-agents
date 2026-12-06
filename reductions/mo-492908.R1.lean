import OMAStatements.S_mo_492908

-- Reduction mo-492908.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_492908_R1

open OMA.S_mo_492908

def H1 : Prop := (∀ t : ℝ, HasDerivAt normal (tangent t) t ∧ ‖normal t‖ = 1 ∧
  ∀ (a : ℝ) (b : ℝ → ℝ), DifferentiableAt ℝ b t →
    (a:ℂ)*deriv (fun u => (b u : ℂ)*tangent u) t =
    ↑(a*deriv b t)*tangent t - ↑(a*b t)*normal t)

def H2 : Prop := (∀ (ψ : ℝ → ℂ) (t : ℝ), spinConnection ψ t = deriv ψ t + I*ψ t/2 ∧
    dirac ψ t = -I*deriv ψ t + ψ t/2)

def H3 : Prop := (∀ (f : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ f t →
    dirac (fun u => frame u * f u) t = frame t * (-I * deriv f t))

def H4 : Prop := (∀ t : ℝ, frame (t + 2*Real.pi) = -frame t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492908.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_492908_R1
