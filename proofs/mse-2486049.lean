import OMAStatements.S_mse_2486049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2486049.main := by
  have hn : Filter.Tendsto (fun x : ℝ => 4 * x + Real.sqrt 5) (nhdsWithin 0 {0}ᶜ) (nhds (Real.sqrt 5)) := by
    have hc : Continuous (fun x : ℝ => 4 * x + Real.sqrt 5) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [mul_zero, zero_add] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hd : Filter.Tendsto (fun x : ℝ => 2 * x ^ 3 + x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun x : ℝ => 2 * x ^ 3 + x ^ 2) := by fun_prop
      have h0 := hc.tendsto 0
      norm_num at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · have h1 : Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
      have hx0' : x ≠ 0 := hx0
      have hsq : 0 < x ^ 2 := by positivity
      show 0 < 2 * x ^ 3 + x ^ 2
      nlinarith [hx.1, hx.2]
  have hinv := tendsto_inv_nhdsGT_zero.comp hd
  have h := Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) hn hinv
  refine h.congr (fun x => ?_)
  simp [div_eq_mul_inv]
