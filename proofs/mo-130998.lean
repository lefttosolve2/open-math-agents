import OMAStatements.S_mo_130998

open Filter Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F _ hinterp z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R := (1 - ‖z‖) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hsub : ball z R ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    have h := dist_triangle w z 0
    have hw' := mem_ball.mp hw
    rw [dist_zero_right, dist_zero_right] at h
    dsimp [R] at hw'
    linarith
  have hc : Cauchy (map (slope F z) (𝓝[≠] z)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    let C := (4 / R) / (R / 2)
    have hC : 0 < C := by dsimp [C]; positivity
    let δ := min (R / 4) (ε / (2 * C))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδR : δ ≤ R / 4 := min_le_left _ _
    have hδε : δ ≤ ε / (2 * C) := min_le_right _ _
    let S : Set ℂ := ball z δ ∩ ({z}ᶜ : Set ℂ)
    have hS : S ∈ 𝓝[≠] z := inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    refine ⟨slope F z '' S, ?_, ?_⟩
    · change (slope F z) ⁻¹' (slope F z '' S) ∈ 𝓝[≠] z
      exact Filter.mem_of_superset hS (subset_preimage_image _ _)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hu' : dist u z < δ := mem_ball.mp hu.1
    have hv' : dist v z < δ := mem_ball.mp hv.1
    have huR : u ∈ ball z R := mem_ball.mpr (by linarith)
    have hvR : v ∈ ball z R := mem_ball.mpr (by linarith)
    obtain ⟨g, hg, hgmap, hgz, hgu, hgv⟩ := hinterp z hz u (hsub huR) v (hsub hvR)
    let D := dslope g z
    have hgD : DifferentiableOn ℂ D (ball z R) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds z hR)).mpr (hg.mono hsub)
    have hnorm (w : ℂ) (hw : w ∈ ball z R) : ‖D w‖ ≤ 2 / R := by
      apply Complex.norm_dslope_le_div_of_mapsTo_ball (hg.mono hsub) _ hw
      intro t ht
      rw [mem_closedBall, dist_eq_norm_sub]
      have ht' : ‖g t‖ < 1 := mem_ball_zero_iff.mp (hgmap (hsub ht))
      have hz'' : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hgmap hz)
      exact (norm_sub_le _ _).trans (by linarith)
    have hsmall : ball u (R / 2) ⊆ ball z R := by
      intro w hw
      have hw' := mem_ball.mp hw
      exact mem_ball.mpr (by linarith [dist_triangle w u z])
    have hmap : MapsTo D (ball u (R / 2)) (closedBall (D u) (4 / R)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans
        (by linarith [hnorm w (hsmall hw), hnorm u huR, add_div (2 : ℝ) 2 R])
    have hdvu : dist v u < 2 * δ := by
      linarith [dist_triangle v z u, dist_comm z u]
    have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hgD.mono hsmall) hmap
      (show v ∈ ball u (R / 2) from mem_ball.mpr (by linarith))
    have hbound : C * (2 * δ) ≤ ε := by
      have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hδε
      nlinarith
    have hDu : D u = slope F z u := by
      rw [show D u = dslope g z u from rfl, dslope_of_ne _ (by simpa using hu.2),
        slope_def_module, slope_def_module, hgu, hgz]
    have hDv : D v = slope F z v := by
      rw [show D v = dslope g z v from rfl, dslope_of_ne _ (by simpa using hv.2),
        slope_def_module, slope_def_module, hgv, hgz]
    rw [← hDu, ← hDv, dist_comm]
    exact (hdist.trans_lt (mul_lt_mul_of_pos_left hdvu hC)).trans_le hbound
  obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr hl).differentiableAt.differentiableWithinAt
