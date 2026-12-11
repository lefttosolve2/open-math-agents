import OMAStatements.S_mse_2012865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2012865.main := by
  intro a h
  have e : (fun N => ∑ n ∈ Finset.range N, (a n - a (n + 1))) = fun N => a 0 - a N := by
    funext N
    exact Finset.sum_range_sub' a N
  rw [e]
  have hc : Filter.Tendsto (fun _ : ℕ => a 0) Filter.atTop (nhds (a 0)) := tendsto_const_nhds
  simpa using hc.sub h
