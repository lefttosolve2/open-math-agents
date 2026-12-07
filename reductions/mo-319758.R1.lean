import OMAStatements.S_mo_319758

-- Reduction mo-319758.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_319758_R1

open OMA.S_mo_319758

def H1 : Prop := IsOpen domain

def H2 : Prop := domain ⊆ Ioo (0 : ℝ) 1

def H3 : Prop := (∀ n f, test f → (∀ x, |f x| ≤ 1) → |current n f| ≤ 1)

def H4 : Prop := (∀ n f, test f → current n (deriv f) = 0) ∧ (∀ f, test f → ∀ᶠ n in atTop, current n f = 0) ∧ (∀ n, (1/2 : ℝ) ≤ flat n) ∧ ¬ Tendsto flat atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_319758.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_319758_R1
