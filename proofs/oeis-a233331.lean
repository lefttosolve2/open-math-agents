import OMAStatements.S_oeis_a233331
import Mathlib

open OMA.S_oeis_a233331

theorem OMA.solution : type_of% @OMA.S_oeis_a233331.main := by
  refine ⟨fun n => ?_, fun n => Nat.cast_nonneg _⟩
  rw [PowerSeries.coeff_mk]
