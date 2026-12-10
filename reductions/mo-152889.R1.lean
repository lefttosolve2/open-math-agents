import OMAStatements.S_mo_152889

-- Reduction mo-152889.R1 of Positive ternary quadratic forms in the same genus that represent the same numbers
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_152889_R1

open OMA.S_mo_152889

def H1 : Prop :=
  Rep Q₁ = Rep Q₂

def H2 : Prop :=
  Rep Q₃ = Rep Q₄

theorem main : H1 → H2 → type_of% @OMA.S_mo_152889.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_152889_R1
