import OMAStatements.S_mo_473957

-- Reduction mo-473957.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_473957_R1

open OMA.S_mo_473957

def H1 : Prop := (∀ i : Fin 5, (normal i).1^2+(normal i).2^2 = 1 ∧
      signedDistance i (vertex i) = 0 ∧ signedDistance (i+1) (vertex i) = 0 ∧
      ∀ j : Fin 5, 0 ≤ signedDistance j (vertex i))

def H2 : Prop := lengthSq (vertex 1) (vertex 2) ≠ lengthSq (vertex 3) (vertex 4)

def H3 : Prop := ∀ (i : Fin 5) (p : ℝ × ℝ), onBisector i p

def H4 : Prop := onBisector (i+1) p ↔ p = (0,0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_473957.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_473957_R1
