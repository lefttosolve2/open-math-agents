import OMAStatements.S_mo_77390

-- Reduction mo-77390.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_77390_R1

open OMA.S_mo_77390

def H1 : Prop := (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ),
      M.PosSemidef → StepOneState M q ∅ z → IsSolution M q z)

def H2 : Prop := exampleMatrix.PosDef

def H3 : Prop := IsSolution exampleMatrix exampleOffset examplePrimal

def H4 : Prop := (¬ ∃ z, StepOneState exampleMatrix exampleOffset ∅ z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_77390.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_77390_R1
