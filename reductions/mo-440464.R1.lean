import OMAStatements.S_mo_440464

-- Reduction mo-440464.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_440464_R1

open OMA.S_mo_440464

def H1 : Prop := (∀ A : M, A ≠ 0 → ∃ B : M, Projective A B ∧ totalSq (columns B) = 1)

def H2 : Prop := (∀ v : Arrows, totalSq v = 1 → ∃ B : M, B ≠ 0 ∧ columns B = v)

def H3 : Prop := (∀ B C : M, totalSq (columns B) = 1 → totalSq (columns C) = 1 →
      (Projective B C ↔ columns C = columns B ∨ columns C = -columns B))

def H4 : Prop := (∀ (A : M) (x : Fin 3 → ℝ), A.mulVec x = ∑ j, x j • columns A j) ∧ (∀ A : M, A.det =
      dotProduct (columns A 0)
        (crossProduct (columns A 1) (columns A 2))) ∧ (∀ (A : M) (t : ℝ), A.charpoly.eval t =
      dotProduct (shifted A t 0)
        (crossProduct (shifted A t 1) (shifted A t 2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440464.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_440464_R1
