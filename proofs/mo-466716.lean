import OMAStatements.S_mo_466716

open OMA.S_mo_466716
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466716.main) := by
  intro h
  obtain ⟨T, ψ, hT, hψ, hc, he⟩ := h (fun s => (s : ℂ)⁻¹) 1
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc 0 h0) (1 / 2) (by norm_num)
  let t := min (δ / 2) (T / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have htT : t < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hi := (he t ⟨ht, htT⟩).1.1
  have hbound : ∀ s ∈ Ioc 0 t, ‖(s : ℂ)⁻¹ * ψ (t - s)‖ ≥ (1 / 2) * s⁻¹ := by
    intro s hs
    have hrs : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hdist : dist (t - s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hrs.1]
      linarith [hs.1]
    have hclose := hd hrs hdist
    rw [hψ, dist_eq_norm] at hclose
    have hn := norm_add_le ((1 : ℂ) - ψ (t - s)) (ψ (t - s))
    rw [sub_add_cancel, norm_one, norm_sub_rev] at hn
    have hnorm : (1 / 2 : ℝ) ≤ ‖ψ (t - s)‖ := by linarith
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm (inv_nonneg.mpr hs.1.le)
  have hj : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc 0 t) volume := by
    have hh := hi.norm.const_mul (2 : ℝ)
    apply hh.mono' (measurable_inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with s hs
    have hb := hbound s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.1.le)]
    linarith
  have hji : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact hj
  rw [intervalIntegrable_inv_iff] at hji
  rcases hji with hzero | hout
  · exact ht.ne hzero
  · exact hout (by rw [uIcc_of_le ht.le]; exact ⟨le_rfl, ht.le⟩)
