import OMAStatements.S_mo_81812

-- Reduction mo-81812.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_81812_R1

open OMA.S_mo_81812

def H1 : Prop := (∀ (n : ℕ) (b x : ℝ), 0 ≤ b → ∀ w : ℂ, w^2 = (x:ℂ) →
      w^n*modifiedI n (2*(Real.sqrt b : ℂ)*w) = ((Real.sqrt b)^n*seriesKernel n n b x : ℝ))

def H2 : Prop := ∀ (n : ℕ) (b c α : ℝ), 0 ≤ b → 0 < c → 0 ≤ α →
      (∫ x in Ioi (0:ℝ), unshifted n b c α x) = transformed n b c α

def H3 : Prop := (∫ x in Ioi (0:ℝ), shifted n b c α x) =
        Real.exp (-c)*(transformed n b c α+compactCorrection n b c α)

def H4 : Prop := ∀ T : ℝ, 0 ≤ T →
        |α*(∫ t in Ioi T, transformIntegrand n b c α t)| ≤
          laplaceValue n b c*Real.exp (-T/2)*(Real.exp (2*α)-1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_81812.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_81812_R1
