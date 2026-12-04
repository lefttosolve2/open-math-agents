import OMAStatements.S_mo_312145
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  refine ⟨PowerSeries.mk 1, ⟨1 - Polynomial.X, ?_⟩, fun h => ?_⟩
  · simpa using PowerSeries.mk_one_mul_one_sub_eq_one (S := A)
  · have h1 : IsNilpotent (1 : A) := by simpa using h 1 le_rfl
    exact not_isNilpotent_one h1
