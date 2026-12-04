import OMAStatements.S_mo_300842
import Mathlib

open OMA.S_mo_300842


theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  exact ⟨MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1), inferInstance,
    fun I => MeasureTheory.Measure.infinitePi_map_restrict _⟩
