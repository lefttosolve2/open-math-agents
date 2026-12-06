import OMAStatements.S_mo_227767

open MeasureTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hdiam : Metric.diam (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  let x : I := ⟨1 / 2, by norm_num⟩
  set r : ℝ := (1 + c) / (4 * c)
  have hc_pos : 0 < c := by linarith
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < Metric.diam (Icc (0 : ℝ) 1) / 2 := by
    rw [hdiam]
    dsimp only [r]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hspec := h x r hr_pos hr_lt
  have hr_half : r < 1 / 2 := by rw [hdiam] at hr_lt; exact hr_lt
  have hball_r : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    change Measure.comap (Subtype.val : I → ℝ) volume (Metric.ball x r) = _
    rw [hme.comap_apply]
    have himg : (Subtype.val : I → ℝ) '' Metric.ball x r = Ioo (1 / 2 - r) (1 / 2 + r) := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨z, _⟩, hz, rfl⟩
        change |z - 1 / 2| < r at hz
        have ⟨h1, h2⟩ := abs_sub_lt_iff.mp hz
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy1, hy2⟩
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨y, hyI⟩, ?_, rfl⟩
        change |y - 1 / 2| < r
        exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [himg, Real.volume_Ioo]
    congr 1
    ring
  have hball_2r : volume (Metric.ball x (2 * r)) ≤ 1 := by
    have hle : volume (Metric.ball x (2 * r)) ≤ volume (Set.univ : Set I) :=
      measure_mono (Set.subset_univ _)
    have huniv : volume (Set.univ : Set I) = 1 := by
      have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      change Measure.comap (Subtype.val : I → ℝ) volume Set.univ = 1
      rw [hme.comap_apply, Subtype.coe_image_univ, Real.volume_Icc]
      norm_num
    exact hle.trans_eq huniv
  have htoReal_r : (volume (Metric.ball x r)).toReal = 2 * r := by
    rw [hball_r, ENNReal.toReal_ofReal (by positivity)]
  have htoReal_2r : (volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hball_2r
    simpa using this
  rw [htoReal_r] at hspec
  have hmul : c * (2 * r) = (1 + c) / 2 := by
    dsimp only [r]
    field_simp [hc_pos.ne']
    ring
  linarith
