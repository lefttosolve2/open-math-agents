import OMAReductions.R_Erdos120_erdos_120_R3
import Mathlib

-- Step Erdos120.erdos_120.R3.H1: hypothesis H1 of reduction Erdos120.erdos_120.R3
-- Credit: @ehsanmok

open MeasureTheory Set

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3.H1 := by
  intro U hU hsum
  refine ⟨measurableSet_Icc.diff (MeasurableSet.iUnion fun m => (hU m).measurableSet), ?_⟩
  have h1 : volume (⋃ m, U m) < 1 := lt_of_le_of_lt (measure_iUnion_le _) hsum
  have hI : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have h2 : volume (Icc (0 : ℝ) 1) - volume (⋃ m, U m) ≤ volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) :=
    le_measure_diff
  rw [hI] at h2
  exact lt_of_lt_of_le (tsub_pos_of_lt h1) h2
