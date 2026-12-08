import OMAStatements.S_mse_2871947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2871947.main := by
  intro G _ H hH
  rw [_root_.commutator_def] at hH
  exact Subgroup.commutator_top_left_le_iff.mp
    (le_trans (Subgroup.commutator_mono le_rfl le_top) hH)
