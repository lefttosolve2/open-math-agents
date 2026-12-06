import OMAStatements.S_mo_46692

-- Reduction mo-46692.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_46692_R1

open OMA.S_mo_46692

def H1 : Prop := ∀ x y : ℝ, deriv (fun t : ℝ => (t^2+y^2)/2) x = x

def H2 : Prop := ∀ x y : ℝ, deriv (fun t : ℝ => (x^2+t^2)/2) y = y

def H3 : Prop := ∀ x y : ℝ, deriv (fun z : ℝ => deriv (fun t : ℝ => (t^2+y^2)/2) z) x = 1

def H4 : Prop := ∀ x y : ℝ, deriv (fun z : ℝ => deriv (fun t : ℝ => (x^2+t^2)/2) z) y = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_46692.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_46692_R1
