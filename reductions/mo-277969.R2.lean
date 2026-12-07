import OMAStatements.S_mo_277969

namespace OMA.R_mo_277969_R2

open OMA.S_mo_277969 MeasureTheory Set

/-- Convert the factorial series to a single real integral. -/
def H1 : Prop :=
  Summable term ∧
    (∑' n : ℕ, term n) =
      ∫ x in Ioi (0 : ℝ), (x * Real.exp (-x)) / (1 - x * Real.exp (-x)) ^ 2

/-- Irrationality of the integral representing the factorial series. -/
def H2 : Prop :=
  Irrational (∫ x in Ioi (0 : ℝ), (x * Real.exp (-x)) / (1 - x * Real.exp (-x)) ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_277969.main := by
  intro ⟨hs, he⟩ hirr
  exact ⟨hs, he.symm ▸ hirr⟩

end OMA.R_mo_277969_R2
