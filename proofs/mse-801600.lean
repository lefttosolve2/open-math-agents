import OMAStatements.S_mse_801600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_801600.main := by
  rintro ⟨L, hL⟩
  have h1 : Filter.Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    hL.mono_left (nhdsWithin_mono _ (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)))
  have h2 : Filter.Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact not_tendsto_nhds_of_tendsto_atTop h2 L h1
