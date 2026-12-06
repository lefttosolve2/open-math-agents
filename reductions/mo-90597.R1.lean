import OMAStatements.S_mo_90597

-- Reduction mo-90597.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_90597_R1

open OMA.S_mo_90597

def H1 : Prop := StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4)

def H2 : Prop := StrictConvexOn ℝ Set.univ objective

def H3 : Prop := (∀ x : ℝ, x ≠ 0 → objective 0 < objective x)

def H4 : Prop := 0 < divergence 1 0 ∧ 0 < divergence (-1) 0 ∧ deriv (deriv objective) 0 = 0 ∧ (∀ r m : ℝ, 0 < r → 0 < m → ¬ StrongConvexOn (Set.Ioo (-r) r) m objective)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_90597.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_90597_R1
