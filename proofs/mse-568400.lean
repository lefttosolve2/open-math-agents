import OMAStatements.S_mse_568400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_568400.main := by
  refine ⟨fun n => ⟨n, Int.floor_intCast n⟩, fun h => ?_⟩
  have h1 : Int.floor (0 : ℝ) = Int.floor (1 / 2 : ℝ) := by
    rw [Int.floor_zero, eq_comm, Int.floor_eq_zero_iff]
    norm_num
  have h2 := h h1
  norm_num at h2
