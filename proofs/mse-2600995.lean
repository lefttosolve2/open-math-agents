import OMAStatements.S_mse_2600995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2600995.main := by
  intro V _ _ T hT v hv
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h2 : s • T v + t • (-v) = 0 := by
    have h3 := congrArg T h
    rwa [map_add, map_smul, map_smul, hT, map_zero] at h3
  have e : (s ^ 2 + t ^ 2) • v = 0 := by
    calc (s ^ 2 + t ^ 2) • v = s • (s • v + t • T v) - t • (s • T v + t • (-v)) := by module
      _ = 0 := by rw [h, h2, smul_zero, smul_zero, sub_zero]
  rcases smul_eq_zero.mp e with h0 | h0
  · constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  · exact absurd h0 hv
