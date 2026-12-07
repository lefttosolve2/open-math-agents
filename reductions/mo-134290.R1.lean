import OMAStatements.S_mo_134290

-- Reduction mo-134290.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_134290_R1

open OMA.S_mo_134290

def H1 : Prop := ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1

def H2 : Prop := ∀ a : ℝ, p 2 = 1

def H3 : Prop := ∀ a : ℝ, p 3 = p (3 - p 2) + p (3 - p 1)

def H4 : Prop := ∀ a : ℝ, deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧ ∀ x : ℝ, x ≤ 3 → 0 < p x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_134290.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_134290_R1
