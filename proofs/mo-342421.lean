import OMAStatements.S_mo_342421

open Set

theorem OMA.solution : type_of% @OMA.S_mo_342421.main := by
  intro X _ Ω A ho hc hA hfront f
  let K := closure Ω \ A
  have hk : IsCompact K := hc.diff hA
  have hsub : K ⊆ Ω := by
    intro x hx
    by_contra h
    have hf : x ∈ frontier Ω := ⟨hx.1, by simpa [ho.interior_eq] using h⟩
    exact hx.2 (hfront hf)
  let L : Set Ω := Subtype.val ⁻¹' K
  have hl : IsCompact L := by
    apply Subtype.isCompact_iff.mpr
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hsub]
  have hnorm (z : Ω) : ‖(f z : ℂ)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using (f z).property
  by_cases hL : L.Nonempty
  · obtain ⟨p, _, hp⟩ := hl.exists_isMaxOn hL
      ((continuous_subtype_val.comp f.continuous).norm.continuousOn)
    have hn := hnorm p
    have hn0 := norm_nonneg (f p : ℂ)
    refine ⟨(1 - ‖(f p : ℂ)‖) / 2, by linarith, by linarith, ?_⟩
    intro z hz
    by_contra h
    have hzL : z ∈ L := ⟨subset_closure z.property, h⟩
    have hz' : ‖(f z : ℂ)‖ ≤ ‖(f p : ℂ)‖ := hp hzL
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro z _
    by_contra h
    exact hL ⟨z, subset_closure z.property, h⟩
