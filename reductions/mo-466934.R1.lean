import OMAStatements.S_mo_466934

-- Reduction mo-466934.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_466934_R1

open OMA.S_mo_466934

def H1 : Prop := ∀ (s r : ℝ), (Real.cos r * Real.cos s)^2 + (Real.cos r * Real.sin s)^2 + (Real.sin r)^2 = 1

def H2 : Prop := ∀ (s r : ℝ), (-Real.cos r * Real.sin s)^2 + (Real.cos r * Real.cos s)^2 = (Real.cos r)^2

def H3 : Prop := ∀ (s r : ℝ), (-Real.sin r * Real.cos s)^2 + (-Real.sin r * Real.sin s)^2 + (Real.cos r)^2 = 1

def H4 : Prop := ∀ (s r : ℝ), (-Real.cos r * Real.sin s) * (-Real.sin r * Real.cos s) +
      (Real.cos r * Real.cos s) * (-Real.sin r * Real.sin s) = 0 ∧ HasDerivAt (fun t => Real.cos r * Real.cos t) (-Real.cos r * Real.sin s) s ∧ HasDerivAt (fun t => Real.cos r * Real.sin t) (Real.cos r * Real.cos s) s ∧ HasDerivAt (fun t => Real.cos t * Real.cos s) (-Real.sin r * Real.cos s) r ∧ HasDerivAt (fun t => Real.cos t * Real.sin s) (-Real.sin r * Real.sin s) r ∧ HasDerivAt Real.sin (Real.cos r) r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_466934.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_466934_R1
