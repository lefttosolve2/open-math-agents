import OMAStatements.S_mo_460115

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  constructor
  · intro b c x₀ hb hc hc₀
    constructor
    · intro hnonneg
      refine ⟨fun x => b x + Real.sqrt (c x),
        hb.add (Real.continuous_sqrt.continuousAt.comp hc), ?_, ?_⟩
      · change b x₀ + Real.sqrt (c x₀) = b x₀
        rw [hc₀, Real.sqrt_zero, add_zero]
      · filter_upwards [hnonneg] with x hx
        rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, heq⟩
      filter_upwards [heq] with x hx
      calc
        0 ≤ (y x - b x) ^ 2 := sq_nonneg _
        _ = c x := sub_eq_zero.mp hx
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin,
      Real.contDiff_sin.neg, Real.sin_zero, by simp, ?_, ?_⟩
    · intro x
      constructor <;> ring
    · have hinterval : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
      have hpunctured : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := by
        change {0}ᶜ ∈ 𝓝[≠] (0 : ℝ)
        exact self_mem_nhdsWithin
      filter_upwards [hinterval, hpunctured] with x hx hx₀
      intro heq
      have hsin : Real.sin x = 0 := by linarith only [heq]
      exact hx₀ ((Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2).mp hsin)
