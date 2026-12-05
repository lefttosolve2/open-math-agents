import OMAStatements.S_mse_923285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_923285.main := by
  intro K V W _ _ _ _ _ _ T hs
  have h := LinearMap.finrank_range_le T
  rwa [LinearMap.range_eq_top.mpr hs, finrank_top] at h
