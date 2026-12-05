import OMAReductions.R_Erdos120_erdos_120_R3
import Mathlib

-- Credit: @wqty123

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hopen hsum
  have hmU : MeasurableSet (⋃ m, U m) := MeasurableSet.iUnion fun m => (hopen m).measurableSet
  constructor
  · exact measurableSet_Icc.diff hmU
  · have hUle : volume (⋃ m, U m) ≤ ∑' m, volume (U m) := measure_iUnion_le U
    have hUone : volume (⋃ m, U m) < 1 := lt_of_le_of_lt hUle hsum
    have hUicc : volume (⋃ m, U m) < volume (Icc (0 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
      exact hUone
    have hpos : 0 < volume (Icc (0 : ℝ) 1) - volume (⋃ m, U m) := tsub_pos_of_lt hUicc
    exact lt_of_lt_of_le hpos le_measure_sdiff
