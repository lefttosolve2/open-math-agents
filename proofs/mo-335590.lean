import OMAStatements.S_mo_335590

open MeasureTheory Metric

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma norm_eq_abs_zero (x : E1) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma dist_eq_abs_sub (x y : E1) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_eq_abs_zero]
  rfl

private lemma continuous_coord0 : Continuous (fun x : E1 => x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

private lemma symm_setIntegral (x : E1) (r : ℝ) (f : E1 → ℝ) :
    ∫ y in closedBall x r, f ((2 : ℝ) • x - y) = ∫ y in closedBall x r, f y := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure E1) ((2 : ℝ) • x)
  have hemb := (MeasurableEquiv.subLeft ((2 : ℝ) • x)).measurableEmbedding
  have hpre : (fun y : E1 => (2 : ℝ) • x - y) ⁻¹' closedBall x r = closedBall x r := by
    ext y
    simp only [Set.mem_preimage, mem_closedBall, dist_eq_abs_sub, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have habs : |2 * x 0 - y 0 - x 0| = |y 0 - x 0| := by
      rw [← abs_neg (y 0 - x 0)]
      congr 1
      ring
    rw [habs]
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb hemb f (closedBall x r)

private lemma avg_ge_of_symm_le {x : E1} {r : ℝ} (hr : 0 < r) {f : E1 → ℝ}
    (hf : Continuous f) (hmid : ∀ y ∈ closedBall x r, 2 * f x ≤ f y + f ((2 : ℝ) • x - y)) :
    f x ≤ ⨍ y in closedBall x r, f y := by
  have hint1 : IntegrableOn f (closedBall x r) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  have hint2 : IntegrableOn (fun y => f ((2 : ℝ) • x - y)) (closedBall x r) :=
    (hf.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)
  have hconst : IntegrableOn (fun _ : E1 => 2 * f x) (closedBall x r) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall x r)
  have hmono := setIntegral_mono_on hconst (hint1.add hint2) measurableSet_closedBall hmid
  change ∫ _ in closedBall x r, (2 * f x) ≤
    ∫ y in closedBall x r, (f y + f ((2 : ℝ) • x - y)) at hmono
  rw [setIntegral_const, smul_eq_mul, integral_add hint1 hint2, symm_setIntegral] at hmono
  have hpos : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, smul_eq_mul]
  have hle : f x * volume.real (closedBall x r) ≤ ∫ y in closedBall x r, f y := by linarith
  have hinv : 0 < (volume.real (closedBall x r))⁻¹ := inv_pos.mpr hpos
  calc f x = (volume.real (closedBall x r))⁻¹ * (f x * volume.real (closedBall x r)) := by
        field_simp [hpos.ne']
    _ ≤ (volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, f y :=
        mul_le_mul_of_nonneg_left hle hinv.le

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335590.main) := by
  intro hmain
  let u : E1 → ℝ := fun _ => 0
  let s : E1 → ℝ := fun x => |x 0|
  let F : Set E1 := {0}
  have hs_cont : Continuous s := continuous_abs.comp continuous_coord0
  have hv_cont : Continuous (fun x => u x - s x) := continuous_const.sub hs_cont
  have hu_sub : OMA.S_mo_335590.SubharmonicOn u (ball 0 1) := by
    refine ⟨upperSemicontinuousOn_const, fun x r _ _ => ?_⟩
    exact ⟨continuousOn_const.integrableOn_compact (isCompact_closedBall x r), by
      simp [u]⟩
  have hs_sub : OMA.S_mo_335590.SubharmonicOn s (ball 0 1) := by
    refine ⟨hs_cont.upperSemicontinuous.upperSemicontinuousOn _, fun x r hr _ => ?_⟩
    refine ⟨hs_cont.continuousOn.integrableOn_compact (isCompact_closedBall x r),
      avg_ge_of_symm_le hr hs_cont fun y _ => ?_⟩
    change 2 * |x 0| ≤ |y 0| + |2 * x 0 - y 0|
    have h := abs_add_le (y 0) (2 * x 0 - y 0)
    have h2 : |2 * x 0| = 2 * |x 0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq : y 0 + (2 * x 0 - y 0) = 2 * x 0 := by ring
    rw [heq, h2] at h
    exact h
  have hF_closed : IsClosed F := isClosed_singleton
  have hF_sub : F ⊆ closure (ball (0 : E1) 1) := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hF_int : interior F = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (interior_subset hx)
    rw [hx0, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    let p : E1 := WithLp.toLp 2 fun _ => ε / 2
    have hp_mem : p ∈ ball (0 : E1) ε := by
      rw [mem_ball, dist_eq_abs_sub]
      simp only [p, PiLp.zero_apply, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hp0 : p = 0 := Set.mem_singleton_iff.mp (hball hp_mem)
    have h0 := congrArg (fun z : E1 => z 0) hp0
    simp only [p, PiLp.zero_apply] at h0
    linarith
  have hv_sub_red : OMA.S_mo_335590.SubharmonicOn (fun x => u x - s x) (ball 0 1 \ F) := by
    refine ⟨hv_cont.upperSemicontinuous.upperSemicontinuousOn _, fun x r hr hsub => ?_⟩
    refine ⟨hv_cont.continuousOn.integrableOn_compact (isCompact_closedBall x r),
      avg_ge_of_symm_le hr hv_cont fun y hy => ?_⟩
    have h0not : (0 : E1) ∉ closedBall x r := fun h0 => (hsub h0).2 (Set.mem_singleton 0)
    rw [mem_closedBall, dist_eq_abs_sub, PiLp.zero_apply, zero_sub, abs_neg, not_le] at h0not
    rw [mem_closedBall, dist_eq_abs_sub] at hy
    change 2 * (0 - |x 0|) ≤ (0 - |y 0|) + (0 - |2 * x 0 - y 0|)
    rcases le_or_gt 0 (x 0) with hx | hx
    · rw [abs_of_nonneg hx] at h0not ⊢
      have hy_pos : 0 < y 0 := by linarith [(abs_le.mp hy).1, h0not]
      have h2y_pos : 0 < 2 * x 0 - y 0 := by linarith [(abs_le.mp hy).2, h0not]
      rw [abs_of_pos hy_pos, abs_of_pos h2y_pos]
      linarith
    · rw [abs_of_neg hx] at h0not ⊢
      have hy_neg : y 0 < 0 := by linarith [(abs_le.mp hy).2, h0not]
      have h2y_neg : 2 * x 0 - y 0 < 0 := by linarith [(abs_le.mp hy).1, h0not]
      rw [abs_of_neg hy_neg, abs_of_neg h2y_neg]
      linarith
  have hv_sub_all := hmain 1 0 1 u s F (by norm_num) hu_sub hs_sub hF_closed hF_sub hF_int hv_sub_red
  have hcb_sub : closedBall (0 : E1) (1 / 2) ⊆ ball (0 : E1) 1 :=
    closedBall_subset_ball (by norm_num)
  have ⟨_, havg⟩ := hv_sub_all.2 0 (1 / 2) (by norm_num) hcb_sub
  let p : E1 := WithLp.toLp 2 fun _ => (3 / 8 : ℝ)
  have hbp_sub : ball p (1 / 16) ⊆ closedBall (0 : E1) (1 / 2) := by
    intro y hy
    rw [mem_ball, dist_eq_abs_sub] at hy
    rw [mem_closedBall, dist_eq_abs_sub]
    simp only [p, PiLp.zero_apply, sub_zero] at hy ⊢
    rw [abs_le]
    rcases abs_lt.mp hy with ⟨h1, h2⟩
    constructor <;> linarith
  have hpos_bp : 0 < volume.real (ball p (1 / 16)) :=
    ENNReal.toReal_pos (measure_ball_pos volume p (by norm_num)).ne'
      (lt_of_le_of_lt (measure_mono hbp_sub) measure_closedBall_lt_top).ne
  have hs_int_cb : IntegrableOn s (closedBall (0 : E1) (1 / 2)) :=
    hs_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E1) (1 / 2))
  have h14_int_bp : IntegrableOn (fun _ : E1 => (1 / 4 : ℝ)) (ball p (1 / 16)) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E1) (1 / 2))).mono_set hbp_sub
  have hs_int_bp : IntegrableOn s (ball p (1 / 16)) := hs_int_cb.mono_set hbp_sub
  have hle1 : ∫ _ in ball p (1 / 16), (1 / 4 : ℝ) ≤ ∫ y in ball p (1 / 16), s y := by
    refine setIntegral_mono_on h14_int_bp hs_int_bp measurableSet_ball fun y hy => ?_
    rw [mem_ball, dist_eq_abs_sub] at hy
    simp only [p] at hy
    have h1 := (abs_lt.mp hy).1
    change 1 / 4 ≤ |y 0|
    rw [abs_of_pos (by linarith)]
    linarith
  have hle2 : ∫ y in ball p (1 / 16), s y ≤ ∫ y in closedBall (0 : E1) (1 / 2), s y :=
    setIntegral_mono_set hs_int_cb (ae_of_all _ fun y => abs_nonneg (y 0))
      (Filter.Eventually.of_forall hbp_sub)
  rw [setIntegral_const, smul_eq_mul] at hle1
  have hint_pos : 0 < ∫ y in closedBall (0 : E1) (1 / 2), s y := by linarith
  have hpos_cb : 0 < volume.real (closedBall (0 : E1) (1 / 2)) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 (by norm_num)).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, smul_eq_mul] at havg
  have hv0 : u 0 - s 0 = 0 := by simp [u, s]
  have hneg_eq : (∫ y in closedBall (0 : E1) (1 / 2), (u y - s y)) =
      -(∫ y in closedBall (0 : E1) (1 / 2), s y) := by
    simp only [u, zero_sub, integral_neg]
  dsimp only at havg
  rw [hv0, hneg_eq] at havg
  have hneg_avg : (volume.real (closedBall (0 : E1) (1 / 2)))⁻¹ *
      -(∫ y in closedBall (0 : E1) (1 / 2), s y) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.mpr hpos_cb) (neg_lt_zero.mpr hint_pos)
  linarith
