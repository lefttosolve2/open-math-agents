import OMAStatements.S_mo_396878

-- Reduction mo-396878.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_396878_R1

open OMA.S_mo_396878

def H1 : Prop := (∀ x y : H, qmul x y = x*y)

def H2 : Prop := ∀ a b c d : ℝ,
  examplePoly (cplx a b) (cplx c d) = 0 ↔ a = 0

def H3 : Prop := b = 0

def H4 : Prop := c = 0 ∧ d = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_396878.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_396878_R1
