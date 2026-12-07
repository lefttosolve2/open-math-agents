import OMAStatements.S_mse_3764802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3764802.main := by
  intro f A B hf hA hB
  by_contra hne
  have hpos : 0 < |B| := abs_pos.mpr hne
  have h1 : ∀ᶠ x in Filter.atTop, |deriv f x - B| < |B| / 2 := by
    have := hB.eventually (Metric.ball_mem_nhds B (half_pos hpos))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  have h2 : Filter.Tendsto (fun x => f (x + 1) - f x) Filter.atTop (nhds (A - A)) :=
    (hA.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)).sub hA
  rw [sub_self] at h2
  have h3 : ∀ᶠ x in Filter.atTop, |f (x + 1) - f x| < |B| / 2 := by
    have := h2.eventually (Metric.ball_mem_nhds 0 (half_pos hpos))
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h3
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f (lt_add_one (max M N)) hf.continuous.continuousOn
    hf.differentiableOn
  have hd : deriv f c = f (max M N + 1) - f (max M N) := by
    rw [hcd]
    ring
  have hc1 := hM c (le_trans (le_max_left _ _) hc.1.le)
  have hc2 := hN (max M N) (le_max_right _ _)
  rw [hd] at hc1
  have := abs_sub_abs_le_abs_sub B (f (max M N + 1) - f (max M N))
  rw [abs_sub_comm B (f (max M N + 1) - f (max M N))] at this
  linarith
