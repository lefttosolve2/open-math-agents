import OMAStatements.S_mse_2966238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2966238.main := by
  have hc : Filter.Tendsto (fun x : ℝ => Real.sqrt x + 1) (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
    have h : Filter.Tendsto (fun x : ℝ => Real.sqrt x + 1) (nhds 0) (nhds (Real.sqrt 0 + 1)) :=
      (Real.continuous_sqrt.tendsto 0).add tendsto_const_nhds
    rw [Real.sqrt_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  have hlt : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ici 0), x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlt, self_mem_nhdsWithin] with x hx1 hx0
  have hx0' : 0 ≤ x := hx0
  have hx1' : x < 1 := hx1
  have hsq := Real.sq_sqrt hx0'
  have hs0 := Real.sqrt_nonneg x
  have hs1 : Real.sqrt x < 1 := by nlinarith
  rw [eq_div_iff (by linarith : Real.sqrt x - 1 < 0).ne]
  linear_combination hsq
