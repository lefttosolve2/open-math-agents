import OMAStatements.S_mo_358820
import Mathlib

open Matrix CategoryTheory
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_358820.main := by
  intro R _ n g
  refine ⟨PUnit.{u_1 + 1}, fun _ => 1, ?_, ?_⟩
  · unfold OMA.S_mo_358820.IsZariskiCover
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨PUnit.unit, rfl⟩
  · intro i
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g0 =>
    refine ⟨GeneralLinearGroup.map (OMA.S_mo_358820.laurentSeriesMap
      (algebraMap R (Localization.Away (1 : R)))) g0, ?_⟩
    rfl
