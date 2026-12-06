import OMAStatements.S_mo_403352

-- Reduction mo-403352.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_403352_R1

open OMA.S_mo_403352

def H1 : Prop := ∀ h : ℝ → ℝ, Measurable h →
    Integrable (fun x => h x ^ 2 * gaussianDensity x) →
    (∀ d : ℕ, 8 ≤ d → HasDerivAt (correlation d h)
      (∫ p : ℝ×ℝ, h p.1 * h p.2 * (((d:ℝ)-2)/(2*Real.pi*(d:ℝ)) *
        (((d:ℝ)-4)/(d:ℝ)) * p.1 * p.2 * weight d 6 (p.1^2+p.2^2))) 0)

def H2 : Prop := ∀ h : ℝ → ℝ, Tendsto (fun d : ℕ => correlation d h 0) atTop
      (𝓝 ((∫ x : ℝ, h x * gaussianDensity x)^2))

def H3 : Prop := ∀ h : ℝ → ℝ, Tendsto (fun d : ℕ => deriv (correlation d h) 0) atTop
      (𝓝 ((∫ x : ℝ, x * h x * gaussianDensity x)^2))

def H4 : Prop := ∀ h : ℝ → ℝ, Tendsto (fun d : ℕ => correlation d h 1) atTop
      (𝓝 (∫ x : ℝ, h x^2 * gaussianDensity x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_403352.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_403352_R1
