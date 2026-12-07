import OMAStatements.S_mo_304342

-- Reduction mo-304342.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_304342_R1

def H1 : Prop := ∀ x : Fin 6 → ℝ, A.mulVec x = 0 ↔ x 0=0

def H2 : Prop := ∀ x : Fin 6 → ℝ, x 1=0

def H3 : Prop := ∀ x : Fin 6 → ℝ, x 2=0

def H4 : Prop := ∀ x : Fin 6 → ℝ, x 3=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_304342.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_304342_R1
