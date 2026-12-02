import OMAStatements.S_mse_5102549
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro ρ hρ hp r hr hlo
  let q := Real.pi / 2
  let f := fun t : ℝ => ρ t - ρ (t + q)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hc : Continuous f := hρ.sub (hρ.comp (continuous_id.add continuous_const))
  have hq₂ : q + q = Real.pi := by dsimp [q]; ring
  have hswap : f q = - f 0 := by
    dsimp [f]
    rw [hq₂]
    have e := hp 0
    rw [zero_add] at e
    rw [e, zero_add]
    ring
  have ht : ∃ t, f t = 0 := by
    by_cases h : f 0 ≤ 0
    · have he : 0 ∈ Set.Icc (f 0) (f q) := ⟨h, by linarith⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc hq hc.continuousOn he
      exact ⟨t, ht⟩
    · have hf : 0 < f 0 := lt_of_not_ge h
      have he : 0 ∈ Set.Icc (f q) (f 0) := ⟨by linarith, hf.le⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hq hc.continuousOn he
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := ht
  have heq : ρ (t + q) = ρ t := by dsimp [f] at ht; linarith
  have hrot (s : ℝ) (h : ρ (s + q) = ρ s) :
      OMA.S_mse_5102549.point ρ (s + q) =
        OMA.S_mse_5102549.quarterTurn (OMA.S_mse_5102549.point ρ s) := by
    apply Prod.ext <;>
      simp [OMA.S_mse_5102549.point, OMA.S_mse_5102549.quarterTurn, h, q,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h₂ : t + q + q = t + Real.pi := by dsimp [q]; ring
  have h₃ : t + Real.pi + q = t + 3 * Real.pi / 2 := by dsimp [q]; ring
  have h₄ : t + Real.pi + q = t + q + Real.pi := by ring
  refine ⟨t, hrot t heq, ?_, ?_, ?_⟩
  · rw [← h₂]
    exact hrot (t + q) (by rw [h₂, hp, heq])
  · rw [← h₃]
    exact hrot (t + Real.pi) (by rw [h₄, hp, hp, heq])
  · change 2 * r ^ 2 ≤ OMA.S_mse_5102549.sqDist
      (OMA.S_mse_5102549.point ρ t) (OMA.S_mse_5102549.point ρ (t + q))
    rw [hrot t heq]
    change 2 * r ^ 2 ≤
      (ρ t * Real.cos t - -(ρ t * Real.sin t)) ^ 2 +
        (ρ t * Real.sin t - ρ t * Real.cos t) ^ 2
    have hd :
        (ρ t * Real.cos t - -(ρ t * Real.sin t)) ^ 2 +
          (ρ t * Real.sin t - ρ t * Real.cos t) ^ 2 = 2 * (ρ t) ^ 2 := by
      linear_combination 2 * (ρ t) ^ 2 * Real.sin_sq_add_cos_sq t
    rw [hd]
    nlinarith [hlo t, mul_nonneg (sub_nonneg.mpr (hlo t)) (show 0 ≤ ρ t + r by linarith [hlo t])]
