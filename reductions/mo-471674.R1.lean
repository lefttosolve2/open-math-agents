import OMAStatements.S_mo_471674

-- Reduction mo-471674.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_471674_R1

open OMA.S_mo_471674

def H1 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E], (∀ C : ℝ, someBound E C ↔ everyBound E C)

def H2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E], (someBound E 1 ↔ ∀ r v : E, orth r v → orth v r)

def H3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E], someBound E 2

def H4 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E], ((∀ C : ℝ, C<2 → ¬ someBound E C) ↔ hasSquare E)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_471674.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_471674_R1
