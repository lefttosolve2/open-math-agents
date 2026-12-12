import OMAStatements.S_mse_2971125
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2971125.main := by
  intro T hT
  constructor
  · intro x y hxy
    have h1 := hT x
    have h2 := hT y
    rw [hxy] at h1
    rw [h1] at h2
    exact add_left_cancel h2
  · intro y
    refine ⟨T y - y, ?_⟩
    rw [map_sub, hT]
    abel
