import OMAStatements.S_mse_1442502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1442502.main := by
  intro X h
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · rw [← closure_subset_iff_isClosed]
    intro x0 hx0
    by_contra hx
    have hcont : ContinuousOn (fun x : ℝ => (x - x0)⁻¹) X := by
      intro x hxX
      have hne : x - x0 ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hx hxX)
      exact ((continuous_id.sub continuous_const).continuousAt.inv₀ hne).continuousWithinAt
    obtain ⟨M, hM⟩ := h _ hcont
    obtain ⟨b, hbX, hb⟩ := Metric.mem_closure_iff.1 hx0 (1 / (|M| + 1)) (by positivity)
    have hbM := hM b hbX
    have hne : b - x0 ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hx hbX)
    have hpos : 0 < |b - x0| := abs_pos.2 hne
    rw [abs_inv] at hbM
    rw [Real.dist_eq, abs_sub_comm] at hb
    have hM0 : 0 ≤ |M| := abs_nonneg M
    have h1 : |b - x0| * (|M| + 1) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |M| + 1)).1 hb
      linarith
    have h2 : 1 ≤ |b - x0| * M := by
      have := mul_le_mul_of_nonneg_left hbM hpos.le
      rwa [mul_inv_cancel₀ hpos.ne'] at this
    have h3 : M ≤ |M| := le_abs_self M
    nlinarith
  · obtain ⟨M, hM⟩ := h id continuousOn_id
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨M, fun x hx => by simpa using hM x hx⟩
