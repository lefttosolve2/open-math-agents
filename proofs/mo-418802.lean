import OMAStatements.S_mo_418802
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  intro α F hF
  exact ⟨Ultrafilter.of F, Ultrafilter.of_le F⟩
