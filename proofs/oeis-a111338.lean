import OMAStatements.S_oeis_a111338
import Mathlib

open OMA.S_oeis_a111338 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111338.main := by
  intro n
  exact ⟨n, rfl⟩
