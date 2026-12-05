import OMAStatements.S_arxiv_2109_13835
import Mathlib

/-!
For fixed s and t, uniform convergence on an interval containing both gives pointwise
convergence of the rescaled curves at s and t, hence convergence of their distances.
These distances are all equal to dist s t (dilation scales by the inverse factor and the
geodesic is an isometry), so by uniqueness of limits the blow-down preserves distances.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale _ hlim
  refine Isometry.of_dist_eq fun s t => ?_
  have hU := hlim (min s t) (max s t)
  have hs : s ∈ Set.Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Set.Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have h1 := (hU.tendsto_at hs).dist (hU.tendsto_at ht)
  have hconst : ∀ n, dist (dilate (scale n)⁻¹ (γ (scale n * s)))
      (dilate (scale n)⁻¹ (γ (scale n * t))) = dist s t := by
    intro n
    have hn := hscale n
    rw [hdilate _ (inv_pos.mpr hn), hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos hn, inv_mul_cancel_left₀ hn.ne']
  have h2 : Filter.Tendsto (fun n : ℕ => dist (dilate (scale n)⁻¹ (γ (scale n * s)))
      (dilate (scale n)⁻¹ (γ (scale n * t)))) Filter.atTop (nhds (dist s t)) := by
    simp only [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2
