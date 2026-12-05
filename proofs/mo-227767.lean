import OMAStatements.S_mo_227767

/-!
# Failure of uniform reverse doubling on the unit interval (proof of OMA.S_mo_227767.main)
-/

namespace OMA.Proof_mo_227767

open MeasureTheory Set
open scoped unitInterval

private lemma diam_Icc_zero_one : Metric.diam (Icc (0 : ℝ) 1) = 1 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy => ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have h := Metric.dist_le_diam_of_mem (Metric.isBounded_Icc (0 : ℝ) 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    simpa [Real.dist_eq] using h

private lemma volume_subtype_Icc (S : Set I) (hS : MeasurableSet S) :
    volume S = volume (Subtype.val '' S) := by
  change (Measure.comap Subtype.val volume) S = volume (Subtype.val '' S)
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => measurableSet_Icc.subtype_image hs) volume hS

lemma main_proof : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, hdoub⟩
  let a : ℝ := max (1 / 4) (1 / (2 * c))
  have ha_ge : 1 / 4 ≤ a := le_max_left _ _
  have ha_ge2 : 1 / (2 * c) ≤ a := le_max_right _ _
  have ha_lt : a < 1 / 2 := by
    have hc_pos : 0 < c := by linarith
    have h12c : 1 / (2 * c) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact max_lt (by norm_num) h12c
  let r : ℝ := (a + 1 / 2) / 2
  have hr_gt_quart : 1 / 4 < r := by dsimp [r]; linarith
  have hr_gt_c : 1 / (2 * c) < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt_half : r < 1 / 2 := by dsimp [r]; linarith
  have hr_lt_diam : r < Metric.diam (Icc (0 : ℝ) 1) / 2 := by
    rw [diam_Icc_zero_one]
    exact hr_lt_half
  let x₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hball_big : Metric.ball x₀ (2 * r) = Set.univ := by
    ext y
    simp only [Metric.mem_ball, Set.mem_univ, iff_true]
    change dist (y : ℝ) (1 / 2 : ℝ) < 2 * r
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [y.2.1, y.2.2]
  have hball_small_img : Subtype.val '' Metric.ball x₀ r = Ioo (1 / 2 - r) (1 / 2 + r) := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change dist (y : ℝ) (1 / 2 : ℝ) < r at hy
      rw [Real.dist_eq, abs_lt] at hy
      constructor <;> linarith
    · rintro ⟨hz1, hz2⟩
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨⟨z, hzI⟩, ?_, rfl⟩
      change dist z (1 / 2 : ℝ) < r
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hvol_big : (volume (Metric.ball x₀ (2 * r))).toReal = 1 := by
    rw [hball_big, volume_subtype_Icc Set.univ MeasurableSet.univ, Set.image_univ,
      Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hvol_small : (volume (Metric.ball x₀ r)).toReal = 2 * r := by
    rw [volume_subtype_Icc _ Metric.isOpen_ball.measurableSet, hball_small_img, Real.volume_Ioo]
    have h2r : (1 / 2 + r) - (1 / 2 - r) = 2 * r := by ring
    rw [h2r, ENNReal.toReal_ofReal (by linarith)]
  have hineq := hdoub x₀ r hr_pos hr_lt_diam
  rw [hvol_big, hvol_small] at hineq
  have hgt : 1 < c * (2 * r) := by
    have hc_pos : 0 < c := by linarith
    have h1 : 1 = c * (2 * (1 / (2 * c))) := by
      field_simp [hc_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left (by linarith : 2 * (1 / (2 * c)) < 2 * r) hc_pos]
  linarith

end OMA.Proof_mo_227767

theorem OMA.solution : type_of% @OMA.S_mo_227767.main :=
  OMA.Proof_mo_227767.main_proof
