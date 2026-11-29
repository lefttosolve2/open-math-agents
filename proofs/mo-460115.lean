import OMAStatements.S_mo_460115

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  constructor
  · intro b c x₀ hb hc hc₀
    constructor
    · intro h
      refine ⟨fun x => b x + Real.sqrt (c x), hb.add (Real.continuous_sqrt.continuousAt.comp hc),
        by simp [hc₀], ?_⟩
      filter_upwards [h] with x hx
      rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, h⟩
      filter_upwards [h] with x hx
      nlinarith [sq_nonneg (y x - b x)]
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      by simp, by simp, fun x => by simp, ?_⟩
    have hopen : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Icc_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hopen.filter_mono nhdsWithin_le_nhds, hne] with x hx hx₀
    intro h
    have hz : Real.sin x = 0 := by linarith
    exact hx₀ (Real.strictMonoOn_sin.injOn hx
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simpa using hz))
