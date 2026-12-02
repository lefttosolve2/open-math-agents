import OMAStatements.S_mo_460115
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  constructor
  · intro b c x₀ hb hc hc0
    constructor
    · intro hnn
      refine ⟨fun x => b x + Real.sqrt (c x), ?_, ?_, ?_⟩
      · exact hb.add (Real.continuous_sqrt.continuousAt.comp hc)
      · show b x₀ + Real.sqrt (c x₀) = b x₀
        rw [hc0, Real.sqrt_zero, add_zero]
      · filter_upwards [hnn] with x hx
        show (b x + Real.sqrt (c x) - b x) ^ 2 - c x = 0
        rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, -, -, hy⟩
      filter_upwards [hy] with x hx
      have h1 : c x = (y x - b x) ^ 2 := by linarith
      rw [h1]
      exact sq_nonneg _
  · refine ⟨fun x => Real.sin x, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      Real.sin_zero, ?_, fun x => ⟨?_, ?_⟩, ?_⟩
    · show -Real.sin 0 = 0
      rw [Real.sin_zero, neg_zero]
    · show Real.sin x ^ 2 - Real.sin x ^ 2 = 0
      ring
    · show (-Real.sin x) ^ 2 - Real.sin x ^ 2 = 0
      ring
    · have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi :=
        eventually_nhdsWithin_of_eventually_nhds
          (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
      have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ≠ 0 := self_mem_nhdsWithin
      filter_upwards [h1, h2] with x hx hx0
      show Real.sin x ≠ -Real.sin x
      intro h
      have h3 : Real.sin x = 0 := by linarith
      exact hx0 ((Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2).1 h3)
