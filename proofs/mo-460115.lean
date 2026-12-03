import OMAStatements.S_mo_460115
import Mathlib

namespace OMA.P_mo_460115

open Filter Topology

theorem solution :
    (∀ (b c : ℝ → ℝ) (x₀ : ℝ), ContinuousAt b x₀ → ContinuousAt c x₀ → c x₀ = 0 →
      ((∀ᶠ x in 𝓝 x₀, 0 ≤ c x) ↔
        (∃ y : ℝ → ℝ, ContinuousAt y x₀ ∧ y x₀ = b x₀ ∧
          ∀ᶠ x in 𝓝 x₀, (y x - b x) ^ 2 - c x = 0))) ∧
    (∃ yPlus yMinus : ℝ → ℝ, ContDiff ℝ ⊤ yPlus ∧ ContDiff ℝ ⊤ yMinus ∧
      yPlus 0 = 0 ∧ yMinus 0 = 0 ∧
      (∀ x, yPlus x ^ 2 - Real.sin x ^ 2 = 0 ∧ yMinus x ^ 2 - Real.sin x ^ 2 = 0) ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), yPlus x ≠ yMinus x)) := by
  refine ⟨?_, ?_⟩
  · intro b c x₀ hb hc hc0
    constructor
    · intro hnonneg
      refine ⟨fun x => b x + Real.sqrt (c x),
        hb.add (Real.continuous_sqrt.continuousAt.comp hc),
        by simp [hc0], ?_⟩
      filter_upwards [hnonneg] with x hx
      rw [add_sub_cancel_left, Real.sq_sqrt hx, sub_self]
    · rintro ⟨y, _, _, heq⟩
      filter_upwards [heq] with x hx
      have hsq : c x = (y x - b x) ^ 2 := by linarith
      rw [hsq]
      exact sq_nonneg _
  · refine ⟨Real.sin, fun x => -Real.sin x,
      Real.contDiff_sin, Real.contDiff_sin.neg,
      Real.sin_zero, by simp,
      fun x => ⟨by ring, by ring⟩, ?_⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with x hx hne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    intro heq
    have hsin0 : Real.sin x = 0 := by linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg := Real.sin_pos_of_pos_of_lt_pi (show 0 < -x by linarith) (by linarith)
      rw [Real.sin_neg] at hneg
      linarith
    · have hpos := Real.sin_pos_of_pos_of_lt_pi hgt hx.2
      linarith

end OMA.P_mo_460115

theorem OMA.solution : type_of% @OMA.S_mo_460115.main :=
  OMA.P_mo_460115.solution
