import OMAStatements.S_mo_300842
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  refine ⟨Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1), inferInstance, ?_⟩
  intro I
  apply Measure.infinitePi_map_restrict
