import OMAStatements.S_mo_85904
import Mathlib

open Filter Topology OMA.S_mo_85904 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs, h0, hy0, hv0, hsol⟩ := h 1 zero_le_one le_rfl (fun _ => -1) id
    ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 0
  have hH : ∀ t ∈ s, HasDerivAt (deriv y) (-1 * heaviside 1 (y t)) t :=
    fun t ht => (hsol t ht).2
  have hD : ∀ t ∈ s, HasDerivAt y (deriv y t) t := fun t ht => (hsol t ht).1.hasDerivAt
  have hd0 : HasDerivAt (deriv y) (-1) 0 := by
    have := hH 0 h0
    rw [hy0] at this
    simpa [heaviside] using this
  have hev1 : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv y t < 0 := by
    have ht := hasDerivAt_iff_tendsto_slope.mp hd0
    have h2 : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope (deriv y) 0 t < 0 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), slope (deriv y) 0 t < 0 :=
      nhdsWithin_mono _ (fun t (ht : 0 < t) => ne_of_gt ht) h2
    filter_upwards [h3, self_mem_nhdsWithin] with t h3t htpos
    have htpos' : (0:ℝ) < t := htpos
    rw [slope_def_field, hv0, sub_zero, sub_zero] at h3t
    exact (div_neg_iff.mp h3t).elim (fun h => absurd h.2 (not_lt.mpr htpos'.le)) (fun h => h.1)
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ s := nhdsWithin_le_nhds (hs.mem_nhds h0)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev1.and hev2)
  have hδ0 : (0:ℝ) < δ := hδ
  have hyneg : ∀ c ∈ Set.Ioo 0 δ, y c < 0 := by
    intro c hc
    have hcont : ContinuousOn y (Set.Icc 0 c) := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst h
        exact (hD 0 h0).continuousAt.continuousWithinAt
      · exact (hD x (hsub ⟨h, lt_of_le_of_lt hx.2 hc.2⟩).2).continuousAt.continuousWithinAt
    obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope y (deriv y) hc.1 hcont
      (fun x hx => hD x (hsub ⟨hx.1, hx.2.trans hc.2⟩).2)
    have hneg := (hsub ⟨hd.1, hd.2.trans hc.2⟩).1
    rw [hdeq, hy0, sub_zero, sub_zero] at hneg
    exact (div_neg_iff.mp hneg).elim (fun h => absurd h.2 (not_lt.mpr hc.1.le)) (fun h => h.1)
  have ht : δ / 2 ∈ Set.Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hcont' : ContinuousOn (deriv y) (Set.Icc 0 (δ / 2)) := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      exact (hH 0 h0).continuousAt.continuousWithinAt
    · exact (hH x (hsub ⟨h, lt_of_le_of_lt hx.2 ht.2⟩).2).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (deriv y)
    (fun x => -1 * heaviside 1 (y x)) ht.1 hcont'
    (fun x hx => hH x (hsub ⟨hx.1, hx.2.trans ht.2⟩).2)
  have hyc := hyneg c ⟨hc.1, hc.2.trans ht.2⟩
  have hz : heaviside 1 (y c) = 0 := by simp [heaviside, hyc]
  simp only [hz, hv0, mul_zero, sub_zero] at hceq
  have hneg := (hsub ht).1
  have ht0 : δ / 2 ≠ 0 := ne_of_gt ht.1
  rw [eq_comm, div_eq_zero_iff] at hceq
  rcases hceq with h | h
  · linarith
  · exact ht0 h
