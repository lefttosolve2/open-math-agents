import OMAStatements.S_mse_3102175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3102175.main := by
  rintro ⟨L, hL⟩
  have hr : Filter.Tendsto (fun x : ℝ => x + Real.sign x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    hL.mono_left (nhdsWithin_mono _ (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
  have hl : Filter.Tendsto (fun x : ℝ => x + Real.sign x) (nhdsWithin 0 (Set.Iio 0)) (nhds L) :=
    hL.mono_left (nhdsWithin_mono _ (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_lt hx)))
  have hr1 : Filter.Tendsto (fun x : ℝ => x + Real.sign x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun x : ℝ => x + 1) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.sign_of_pos hx]
  have hl1 : Filter.Tendsto (fun x : ℝ => x + Real.sign x) (nhdsWithin 0 (Set.Iio 0)) (nhds (-1)) := by
    have hc : Continuous (fun x : ℝ => x + -1) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.sign_of_neg hx]
  have e1 := tendsto_nhds_unique hr hr1
  have e2 := tendsto_nhds_unique hl hl1
  linarith
