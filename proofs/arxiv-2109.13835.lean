import OMAStatements.S_arxiv_2109_13835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale _ hlim
  refine Isometry.of_dist_eq fun s t => ?_
  have hs : s ∈ Set.Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Set.Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have h1 := (hlim (min s t) (max s t)).tendsto_at hs
  have h2 := (hlim (min s t) (max s t)).tendsto_at ht
  have h3 := h1.dist h2
  have hconst : ∀ n, dist (dilate (scale n)⁻¹ (γ (scale n * s)))
      (dilate (scale n)⁻¹ (γ (scale n * t))) = dist s t := by
    intro n
    rw [hdilate _ (inv_pos.mpr (hscale n)), hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos (hscale n), ← mul_assoc, inv_mul_cancel₀ (hscale n).ne', one_mul]
  have h4 : Filter.Tendsto (fun _ : ℕ => dist s t) Filter.atTop
      (nhds (dist (blowDown s) (blowDown t))) := h3.congr hconst
  exact (tendsto_nhds_unique tendsto_const_nhds h4).symm
