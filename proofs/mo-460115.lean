import OMAStatements.S_mo_460115
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  refine ⟨?_, ?_⟩
  · intro b c x₀ hb hc hc0
    constructor
    · intro hpos
      refine ⟨fun x => b x + Real.sqrt (c x), ?_, ?_, ?_⟩
      · exact hb.add (Real.continuous_sqrt.continuousAt.comp hc)
      · simp [hc0]
      · filter_upwards [hpos] with x hx
        simp [Real.sq_sqrt hx]
    · rintro ⟨y, -, -, hy⟩
      filter_upwards [hy] with x hx
      have : c x = (y x - b x) ^ 2 := by linarith
      rw [this]; positivity
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg, by simp,
      by simp, fun x => ⟨by ring, by ring⟩, ?_⟩
    have h : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Set.Ioo (-Real.pi) Real.pi \ {0} := by
      apply eventually_nhdsWithin_iff.mpr
      have : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
      filter_upwards [this] with x hx hx0
      exact ⟨hx, hx0⟩
    filter_upwards [h] with x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hx0 : x ≠ 0 := h3
    intro heq
    have hs : Real.sin x = 0 := by linarith
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have : Real.sin x < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt h1
      linarith
    · have : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hgt h2
      linarith
