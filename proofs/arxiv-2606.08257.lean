import OMAStatements.S_arxiv_2606_08257

-- Problem: arxiv-2606.08257 (statement written in this run, statements/arxiv-2606.08257.lean)
-- Credit: @julianibarz

open scoped Gradient Topology Asymptotics
open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08257.main := by
  intro Ω B u G f K _ hB _ hu _ hfΩ hinv hf w
  have hw : ∀ p ∈ B, HasGradientAt w (f p) p := by
    intro p hp
    have hsets : B ∈ 𝓝 p := hB.mem_nhds hp
    have hcont : Tendsto f (𝓝 p) (𝓝 (f p)) := by
      simpa only [ContinuousWithinAt, hB.nhdsWithin_eq hp] using hf.continuousOn p hp
    have hlinear : (fun q => f q - f p) =O[𝓝 p] (fun q => q - p) :=
      IsBigO.of_bound (K : ℝ) (by
        filter_upwards [hsets] with q hq
        simpa only [← dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hf) q hq p hp)
    have hg : HasGradientAt u p (f p) := by
      simpa only [hinv.2 hp] using hu (f p) (hfΩ hp)
    have hremainder : (fun q => u (f q) - u (f p) - inner ℝ p (f q - f p)) =o[𝓝 p]
        (fun q => q - p) :=
      ((hasGradientAt_iff_isLittleO.mp hg).comp_tendsto hcont).trans_isBigO hlinear
    have hcross : (fun q => inner ℝ (q - p) (f q - f p)) =o[𝓝 p] (fun q => q - p) := by
      apply IsLittleO.of_bound
      intro ε hε
      filter_upwards [hcont.eventually (Metric.ball_mem_nhds (f p) hε)] with q hq
      have hq' : ‖f q - f p‖ < ε := by
        simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hq
      calc
        ‖inner ℝ (q - p) (f q - f p)‖ ≤ ‖q - p‖ * ‖f q - f p‖ := by
          simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (q - p) (f q - f p)
        _ ≤ ε * ‖q - p‖ := by
          rw [mul_comm ε]
          exact mul_le_mul_of_nonneg_left hq'.le (norm_nonneg _)
    have hidentity : (fun q => w q - w p - inner ℝ (f p) (q - p)) =
        (fun q => inner ℝ (q - p) (f q - f p) -
          (u (f q) - u (f p) - inner ℝ p (f q - f p))) := by
      funext q
      change inner ℝ q (f q) - u (f q) - (inner ℝ p (f p) - u (f p)) -
        inner ℝ (f p) (q - p) =
        inner ℝ (q - p) (f q - f p) - (u (f q) - u (f p) - inner ℝ p (f q - f p))
      rw [real_inner_comm (q - p) (f p)]
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [hasGradientAt_iff_isLittleO, hidentity]
    exact hcross.sub hremainder
  refine ⟨hw, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro p hp q hq
  rw [(hw p hp).gradient, (hw q hq).gradient]
  exact lipschitzOnWith_iff_dist_le_mul.mp hf p hp q hq
