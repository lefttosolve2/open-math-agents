import OMAStatements.S_mse_164723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_164723.main := by
  intro H
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = if x = 0 then 1 else 0 := ⟨_, fun x => rfl⟩
  refine absurd (H f ?_) ?_
  · intro x
    by_cases hx : x = 0
    · subst hx
      refine tendsto_const_nhds.congr (fun h => ?_)
      rw [hf, hf]
      by_cases hh : h = 0
      · simp [hh]
      · have h1 : (0 : ℝ) + h ≠ 0 := by simpa using hh
        have h2 : (0 : ℝ) - h ≠ 0 := by simpa using hh
        rw [if_neg h1, if_neg h2, sub_zero]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (abs_pos.mpr hx)] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have h1 : x + h ≠ 0 := by
        intro e
        have e2 : x = -h := by linarith
        rw [e2, abs_neg] at hh
        exact lt_irrefl _ hh
      have h2 : x - h ≠ 0 := by
        intro e
        have e2 : x = h := by linarith
        rw [e2] at hh
        exact lt_irrefl _ hh
      rw [hf, hf, if_neg h1, if_neg h2, sub_zero]
  · intro hc
    have h1 : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
      (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : ∀ n : ℕ, f (1 / ((n : ℝ) + 1)) = 0 := by
      intro n
      rw [hf, if_neg (by positivity)]
    have h3 : f 0 = 1 := by
      rw [hf, if_pos rfl]
    rw [h3] at h1
    have h4 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun n => (h2 n).symm))
    norm_num at h4
