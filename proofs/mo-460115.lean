import OMAStatements.S_mo_460115
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  refine ⟨?_, ?_⟩
  · intro b c x₀ hb hc hc0
    constructor
    · intro h
      refine ⟨fun x => b x + Real.sqrt (c x), ?_, ?_, ?_⟩
      · exact hb.add (Real.continuous_sqrt.continuousAt.comp hc)
      · simp [hc0]
      · filter_upwards [h] with x hx
        rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, hy⟩
      filter_upwards [hy] with x hx
      nlinarith [sq_nonneg (y x - b x)]
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg, ?_, ?_, ?_, ?_⟩
    · exact Real.sin_zero
    · simp
    · intro x
      refine ⟨sub_self _, ?_⟩
      simp
    · have hI : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
      filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with x hx hx0
      intro h
      have hs : Real.sin x = 0 := by linarith
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hneg hx.1
        linarith
      · have := Real.sin_pos_of_pos_of_lt_pi hpos hx.2
        linarith
