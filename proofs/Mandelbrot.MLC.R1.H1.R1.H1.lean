import OMAReductions.R_Mandelbrot_MLC_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `Mandelbrot.MLC.R1.H1.R1.H1`

Proves the boundary-landing theorem for exterior holomorphic bijections `F : {1 < ‖z‖} → Mᶜ`:
1. Since `F (w k) ∈ Mᶜ` for all `k` and `F (w k) → y`, we have `y ∈ closure Mᶜ`.
2. If `y ∉ M`, then `y = F z₀` for some `z₀` with `1 < ‖z₀‖`. By `DifferentiableOn.analyticAt` and
   the holomorphic open mapping theorem (`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`),
   injectivity of `F` forces `F '' ball z₀ r ∈ 𝓝 y` for `r = (‖z₀‖ - 1) / 2 > 0`. Thus for large
   `k`, `F (w k) ∈ F '' ball z₀ r` and `‖w k‖ < 1 + r`, contradicting injectivity of `F` since
   every `z ∈ ball z₀ r` satisfies `‖z‖ > 1 + r`.
Hence `y ∈ M ∩ closure Mᶜ ⊆ closure M ∩ closure Mᶜ = frontier M`.
-/

open Set Metric Topology Filter

theorem OMA.solution : OMA.R_Mandelbrot_MLC_R1_H1_R1.H1 := by
  intro M F w y hdiff hbij hwgt hwnorm htend
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_, ?_⟩
  · refine subset_closure ?_
    by_contra hyM
    have hyMc : y ∈ Mᶜ := hyM
    obtain ⟨z₀, hz₀, hFz₀⟩ := hbij.surjOn hyMc
    have hz₀_gt : 1 < ‖z₀‖ := hz₀
    let r : ℝ := (‖z₀‖ - 1) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hball_sub : ball z₀ r ⊆ {z : ℂ | 1 < ‖z‖} := by
      intro z hz
      have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z₀‖ - ‖z‖ ≤ ‖z₀ - z‖ := norm_sub_norm_le z₀ z
      have hsym : ‖z₀ - z‖ = ‖z - z₀‖ := norm_sub_rev z₀ z
      dsimp [r] at hdist
      show 1 < ‖z‖
      linarith
    have hdom_nhds : {z : ℂ | 1 < ‖z‖} ∈ 𝓝 z₀ :=
      Filter.mem_of_superset (ball_mem_nhds z₀ hr) hball_sub
    have han : AnalyticAt ℂ F z₀ := hdiff.analyticAt hdom_nhds
    have hnotconst : ¬ (∀ᶠ z in 𝓝 z₀, F z = F z₀) := by
      intro hconst
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hconst
      let ε : ℝ := min (δ / 2) (r / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      let z₁ : ℂ := z₀ + (ε : ℂ)
      have hdist1 : dist z₁ z₀ = ε := by
        simp only [z₁, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg hε.le]
      have hz₁_ne : z₁ ≠ z₀ := by
        intro h
        rw [h, dist_self] at hdist1
        linarith
      have hz₁_ball : z₁ ∈ ball z₀ r := by
        rw [Metric.mem_ball, hdist1]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hz₁_eq : F z₁ = F z₀ := hδ_sub (by
        rw [hdist1]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      exact hz₁_ne (hbij.injOn (hball_sub hz₁_ball) hz₀ hz₁_eq)
    have hopen : 𝓝 (F z₀) ≤ Filter.map F (𝓝 z₀) :=
      han.eventually_constant_or_nhds_le_map_nhds.resolve_left hnotconst
    have himg_nhds : F '' ball z₀ r ∈ 𝓝 y := by
      rw [← hFz₀]
      exact hopen (Filter.image_mem_map (ball_mem_nhds z₀ hr))
    have hev_img : ∀ᶠ k in atTop, F (w k) ∈ F '' ball z₀ r := htend.eventually himg_nhds
    have hev_norm : ∀ᶠ k in atTop, ‖w k‖ < 1 + r :=
      hwnorm.eventually (isOpen_Iio.mem_nhds (by linarith : (1 : ℝ) < 1 + r))
    obtain ⟨k, ⟨z, hz_ball, hz_eq⟩, hwk_lt⟩ := (hev_img.and hev_norm).exists
    have hwk_eq : w k = z := hbij.injOn (hwgt k) (hball_sub hz_ball) hz_eq.symm
    rw [hwk_eq] at hwk_lt
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
    have htri : ‖z₀‖ - ‖z‖ ≤ ‖z₀ - z‖ := norm_sub_norm_le z₀ z
    have hsym : ‖z₀ - z‖ = ‖z - z₀‖ := norm_sub_rev z₀ z
    dsimp [r] at hdist hwk_lt
    linarith
  · exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun k => hbij.mapsTo (hwgt k))
