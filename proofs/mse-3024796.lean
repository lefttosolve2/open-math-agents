import OMAStatements.S_mse_3024796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3024796.main := by
  intro K V _ _ _ T h hne
  ext v
  have hTT : T (T v) = v := by
    have h' := LinearMap.congr_fun h v
    simpa using h'
  have hw : T (T v - v) = -(T v - v) := by
    rw [map_sub, hTT]
    abel
  have h0 := hne _ hw
  have h1 : T v = v := sub_eq_zero.mp h0
  simpa using h1
