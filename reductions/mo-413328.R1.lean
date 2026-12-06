import OMAStatements.S_mo_413328

-- Reduction mo-413328.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_413328_R1

open OMA.S_mo_413328

def H1 : Prop := (∀ t x y, (flow t x y).1^2 + (flow t x y).2^2 = x^2+y^2)

def H2 : Prop := (∀ x y, flow 0 x y = (x,y) ∧ flow 1 x y = (x,y))

def H3 : Prop := HasDerivAt (fun t => (flow t 1 0).2) (2*Real.pi) 0

def H4 : Prop := 2*Real.pi ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_413328.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_413328_R1
