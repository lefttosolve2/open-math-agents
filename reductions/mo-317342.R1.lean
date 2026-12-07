import OMAStatements.S_mo_317342

-- Reduction mo-317342.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_317342_R1

open OMA.S_mo_317342

def H1 : Prop := (∀ i, ContDiff ℝ ∞ (fun t => curve t i))

def H2 : Prop := Function.Periodic curve (2*π)

def H3 : Prop := (∀ t, 0 < w t ∧ (∀ i, deriv (fun s => curve s i) t = w t * T t i) ∧ (∑ i, T t i ^ 2) = 1 ∧ (∑ i, (deriv (fun s => T s i) t)^2) = w t ^ 2)

def H4 : Prop := (∀ a b c d : ℝ, (∀ t, a * curve t 0 + b * curve t 1 + c * curve t 2 = d) → a = 0 ∧ b = 0 ∧ c = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_317342.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_317342_R1
