import OMAStatements.S_mo_227767

namespace OMA.P_mo_227767

open OMA.S_mo_227767 MeasureTheory Set
open scoped unitInterval

theorem solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc1, h⟩
  have hdiam : Metric.diam (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  -- Take x = 1/2 ∈ I and r = (1 / 2) * (1 - ε) with small ε > 0
  let x : I := ⟨1 / 2, by norm_num, by norm_num⟩
  -- Pick r ∈ (0, 1/2) such that 2 * r > 1 / c (i.e. c * (2 * r) > 1)
  let r : ℝ := (1 / 2 + 1 / (2 * c)) / 2
  have hc_pos : 0 < c := by linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < Metric.diam (Icc (0 : ℝ) 1) / 2 := by
    rw [hdiam]
    have hinv : 1 / (2 * c) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [r]; linarith
  have hcr : 1 < c * (2 * r) := by
    have h1 : 2 * r = (1 + 1 / c) / 2 := by dsimp only [r]; field_simp [hc_pos.ne']
    rw [h1]
    have h2 : c * ((1 + 1 / c) / 2) = (c + 1) / 2 := by field_simp [hc_pos.ne']
    rw [h2]; linarith
  have hbound := h x r hr_pos hr_lt
  have hball_r : Metric.ball x r = Subtype.val ⁻¹' Ioo (1 / 2 - r) (1 / 2 + r) := by
    ext y
    simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.mem_preimage, Set.mem_Ioo,
      abs_sub_lt_iff, x]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hvol_r : (volume (Metric.ball x r)).toReal = 2 * r := by
    rw [hball_r]
    have hsub : Ioo (1 / 2 - r) (1 / 2 + r) ⊆ Icc (0 : ℝ) 1 := by
      intro z hz
      rw [hdiam] at hr_lt
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hmeas : volume (Subtype.val ⁻¹' Ioo (1 / 2 - r) (1 / 2 + r) : Set I) =
        volume (Ioo (1 / 2 - r) (1 / 2 + r)) := by
      change Measure.comap Subtype.val volume (Subtype.val ⁻¹' Ioo (1 / 2 - r) (1 / 2 + r) : Set I) = _
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs)
        _ (measurableSet_Ioo.preimage measurable_subtype_coe)]
      have him : Subtype.val '' (Subtype.val ⁻¹' Ioo (1 / 2 - r) (1 / 2 + r) : Set I) =
          Ioo (1 / 2 - r) (1 / 2 + r) := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨hsub hz, hz⟩⟩
      rw [him]
    rw [hmeas, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hvol_2r : (volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have hle : volume (Metric.ball x (2 * r)) ≤ volume (Set.univ : Set I) :=
      measure_mono (Set.subset_univ _)
    have huniv : volume (Set.univ : Set I) = 1 := by
      change Measure.comap Subtype.val volume (Set.univ : Set I) = 1
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => MeasurableEmbedding.subtype_coe measurableSet_Icc |>.measurableSet_image.mpr hs)
        _ MeasurableSet.univ]
      have him : Subtype.val '' (Set.univ : Set I) = Icc (0 : ℝ) 1 := by
        ext z; simp
      rw [him, Real.volume_Icc]; norm_num
    rw [huniv] at hle
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top).mpr hle
      |>.trans (by simp)
  rw [hvol_r] at hbound
  linarith

end OMA.P_mo_227767

theorem OMA.solution : type_of% @OMA.S_mo_227767.main :=
  OMA.P_mo_227767.solution
