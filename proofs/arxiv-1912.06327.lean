import OMAStatements.S_arxiv_1912_06327

open Set Metric

private lemma contDiff_poly {n : ℕ} (a : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ContDiff ℝ 1 (fun y => a + L y) :=
  contDiff_const.add L.contDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _hfE hf_nonneg x hxE
  constructor
  · intro hfx_pos
    ext P
    constructor
    · intro hP
      exact hP.1
    · intro hP
      refine ⟨hP, ?_⟩
      rcases hP with ⟨⟨a, L, hPL⟩, hPx⟩
      set r : ℝ := f x / (‖L‖ + 1)
      have hr_pos : 0 < r := div_pos hfx_pos (by positivity)
      let b : ContDiffBump x :=
        { rIn := r / 2
          rOut := r
          rIn_pos := half_pos hr_pos
          rIn_lt_rOut := half_lt_self hr_pos }
      let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => b y * P y
      have hP_eq : P = fun y => a + L y := funext hPL
      have hP_contDiff : ContDiff ℝ 1 P := by
        rw [hP_eq]
        exact contDiff_poly a L
      have hb_contDiff : ContDiff ℝ 1 (b : EuclideanSpace ℝ (Fin n) → ℝ) :=
        b.contDiff
      have hF_contDiff : ContDiff ℝ 1 F := hb_contDiff.mul hP_contDiff
      have hP_pos_ball : ∀ y ∈ ball x r, 0 ≤ P y := by
        intro y hy
        have hdiff : |P y - P x| ≤ ‖L‖ * ‖y - x‖ := by
          rw [hPL y, hPL x]
          have : a + L y - (a + L x) = L (y - x) := by
            rw [map_sub]
            ring
          rw [this]
          exact L.le_opNorm (y - x)
        have h1 : ‖L‖ * ‖y - x‖ < f x := by
          have hy' : ‖y - x‖ < r := mem_ball.mp hy
          calc
            ‖L‖ * ‖y - x‖ ≤ ‖L‖ * r := by
              exact mul_le_mul_of_nonneg_left hy'.le (norm_nonneg L)
            _ < (‖L‖ + 1) * r := by
              apply mul_lt_mul_of_pos_right _ hr_pos
              linarith
            _ = f x := by
              dsimp [r]
              have hne : ‖L‖ + 1 ≠ 0 := by positivity
              field_simp
        linarith [abs_sub_lt_iff.mp (lt_of_le_of_lt hdiff h1), hPx]
      have hF_nonneg : ∀ y, 0 ≤ F y := by
        intro y
        by_cases hy : y ∈ ball x r
        · exact mul_nonneg (b.nonneg' y) (hP_pos_ball y hy)
        · have hby : b y = 0 := b.zero_of_le_dist (by
            simpa [b, dist_eq_norm, mem_ball] using hy)
          simp [F, hby]
      have hF_out : ∀ y, y ∉ closedBall x r → F y = 0 := by
        intro y hy
        have hy' : y ∉ ball x r := fun h => hy (ball_subset_closedBall h)
        have hby : b y = 0 := b.zero_of_le_dist (by
          simpa [b, dist_eq_norm, mem_ball] using hy')
        simp [F, hby]
      have hF_bdd : ∃ C : ℝ, ∀ y, |F y| ≤ C := by
        have hcomp : IsCompact (closedBall x r) := isCompact_closedBall x r
        rcases hcomp.exists_bound_of_continuousOn hF_contDiff.continuous.continuousOn with ⟨C, hC⟩
        refine ⟨max C 0, fun y => ?_⟩
        by_cases hy : y ∈ closedBall x r
        · exact (hC y hy).trans (le_max_left _ _)
        · simp [hF_out y hy]
      have hdf_cont : Continuous (fun y => ‖fderiv ℝ F y‖) :=
        (hF_contDiff.continuous_fderiv (by norm_num)).norm
      have hdf_out : ∀ y, y ∉ closedBall x r → ‖fderiv ℝ F y‖ = 0 := by
        intro y hy
        have hev : F =ᶠ[nhds y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
          exact hF_out z hz
        rw [hev.fderiv_eq]
        simp
      have hdf_bdd : ∃ C : ℝ, ∀ y, ‖fderiv ℝ F y‖ ≤ C := by
        have hcomp : IsCompact (closedBall x r) := isCompact_closedBall x r
        rcases hcomp.exists_bound_of_continuousOn hdf_cont.continuousOn with ⟨C, hC⟩
        refine ⟨max C 0, fun y => ?_⟩
        by_cases hy : y ∈ closedBall x r
        · have hle := hC y hy
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
          exact hle.trans (le_max_left _ _)
        · rw [hdf_out y hy]
          exact le_max_right _ _
      refine ⟨F, ⟨hF_contDiff, hF_bdd, hdf_bdd, hF_nonneg⟩, ?_⟩
      have hFP_nhds : F =ᶠ[nhds x] P := by
        filter_upwards [b.eventuallyEq_one] with y hy
        simp [F, hy]
      have hFx : F x = P x := hFP_nhds.eq_of_nhds
      have hdf : fderiv ℝ F x = fderiv ℝ P x := hFP_nhds.fderiv_eq
      have hdP : fderiv ℝ P x = L := by
        rw [hP_eq]
        have h1 : HasFDerivAt (fun y => a + L y) (0 + L) x :=
          (hasFDerivAt_const a x).add L.hasFDerivAt
        rw [zero_add] at h1
        exact h1.fderiv
      ext y
      dsimp [OMA.S_arxiv_1912_06327.jet1]
      rw [hFx, hdf, hdP, hPL y, hPL x, map_sub]
      ring
  · intro hfx_zero
    ext P
    constructor
    · rintro ⟨⟨hP, hPx⟩, F, ⟨hF_cd, _, _, hF_nonneg⟩, rfl⟩
      have hFx : F x = 0 := by
        have : OMA.S_arxiv_1912_06327.jet1 F x x = F x := by
          simp [OMA.S_arxiv_1912_06327.jet1]
        linarith [hPx, hfx_zero]
      have hmin : IsLocalMin F x := Filter.Eventually.of_forall (fun y => by
        rw [hFx]
        exact hF_nonneg y)
      have hdf : fderiv ℝ F x = 0 := hmin.fderiv_eq_zero
      ext y
      simp [OMA.S_arxiv_1912_06327.jet1, hFx, hdf]
    · intro hP0
      rw [Set.mem_singleton_iff] at hP0
      subst hP0
      refine ⟨⟨⟨0, 0, fun y => by simp⟩, by simp [hfx_zero]⟩, 0, ?_, ?_⟩
      · refine ⟨contDiff_const, ⟨0, fun _ => by simp⟩, ⟨0, fun _ => by simp⟩, fun _ => le_rfl⟩
      · ext y
        simp [OMA.S_arxiv_1912_06327.jet1]
