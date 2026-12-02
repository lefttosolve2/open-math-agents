import OMAStatements.S_mo_460115

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  constructor
  · intro b c x₀ hb hc hc₀
    constructor
    · intro hnonneg
      refine ⟨fun x => b x + Real.sqrt (c x), hb.add hc.sqrt, by simp [hc₀], ?_⟩
      filter_upwards [hnonneg] with x hx
      rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, hy⟩
      filter_upwards [hy] with x hx
      rw [← sub_eq_zero.mp hx]
      exact sq_nonneg _
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      by simp, by simp, ?_, ?_⟩
    · intro x
      simp
    · have hnear : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
      have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
      filter_upwards [hnear, hne] with x hx hx₀ heq
      have hsin : Real.sin x = 0 := by linarith
      exact hx₀ ((Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2).mp hsin)
