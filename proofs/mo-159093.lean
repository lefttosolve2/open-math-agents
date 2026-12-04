import OMAStatements.S_mo_159093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f h hlim
  refine ⟨?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have ht : Filter.Tendsto (fun n => dist (fs n x) (fs n y)) Filter.atTop
        (nhds (dist (f x) (f y))) := Filter.Tendsto.dist (hlim x hx) (hlim y hy)
    exact le_of_tendsto' ht
      (fun n => (lipschitzOnWith_iff_dist_le_mul.mp (h n).1) x hx y hy)
  · have h0 : Filter.Tendsto (fun n => fs n 0) Filter.atTop (nhds (f 0)) :=
      hlim 0 (by simp)
    have hc : (fun n => fs n 0) = fun _ => (0 : ℝ) := funext fun n => (h n).2
    rw [hc] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
