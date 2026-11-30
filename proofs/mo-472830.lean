import OMAStatements.S_mo_472830

open MeasureTheory
open OMA.S_mo_472830

namespace OMA.P_mo_472830

section MeasureBasics

variable (n : ℕ)

private lemma volume_unitBall_pos : 0 < volume (unitBall n) :=
  Metric.measure_ball_pos volume (0 : EuclideanSpace ℂ (Fin n)) zero_lt_one

private lemma volume_unitBall_lt_top : volume (unitBall n) < ⊤ :=
  measure_ball_lt_top

private lemma volume_unitBall_ne_zero : volume (unitBall n) ≠ 0 :=
  ne_of_gt (volume_unitBall_pos n)

private lemma volume_unitBall_ne_top : volume (unitBall n) ≠ ⊤ :=
  ne_of_lt (volume_unitBall_lt_top n)

private instance instIsProbabilityMeasureBallMeasure : IsProbabilityMeasure (ballMeasure n) := by
  constructor
  simp only [ballMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_unitBall_ne_zero n) (volume_unitBall_ne_top n)

private lemma integral_ballMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℂ (Fin n) → E) :
    ∫ z, F z ∂(ballMeasure n) = (volume (unitBall n)).toReal⁻¹ • ∫ z in unitBall n, F z := by
  rw [ballMeasure, integral_smul_measure, ENNReal.toReal_inv]

private lemma integrable_ballMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {F : EuclideanSpace ℂ (Fin n) → E} :
    Integrable F (ballMeasure n) ↔ IntegrableOn F (unitBall n) volume := by
  rw [ballMeasure, IntegrableOn]
  have hinv_ne_zero : (volume (unitBall n))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (volume_unitBall_ne_top n)
  have hinv_ne_top : (volume (unitBall n))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (volume_unitBall_ne_zero n)
  exact integrable_smul_measure hinv_ne_zero hinv_ne_top

private lemma ae_mem_unitBall : ∀ᵐ z ∂(ballMeasure n), z ∈ unitBall n := by
  rw [ballMeasure, ae_iff]
  simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero,
    volume_unitBall_ne_top, false_or]
  change (volume.restrict (unitBall n)) (unitBall n)ᶜ = 0
  rw [unitBall, Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl]
  simp

private lemma norm_sq_L2_eq_integral (g : Lp ℂ 2 (ballMeasure n)) :
    ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂(ballMeasure n) := by
  have hre : ((@inner ℂ _ _ g g)).re = ‖g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← hre, L2.inner_def]
  have hint : Integrable (fun z => @inner ℂ _ _ (g z) (g z)) (ballMeasure n) :=
    L2.integrable_inner g g
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  congr 1
  ext z
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

end MeasureBasics

section MeanValue

private noncomputable def rotEquiv (n : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) • z
  invFun z := Complex.exp (-(θ : ℂ) * Complex.I) • z
  map_add' z₁ z₂ := smul_add _ _ _
  map_smul' c z := by
    simp only [RingHom.id_apply]
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm, ← smul_smul]
  left_inv z := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add]
    simp
  right_inv z := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add]
    simp
  norm_map' z := by
    change ‖Complex.exp ((θ : ℂ) * Complex.I) • z‖ = ‖z‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma rotEquiv_measurePreserving (n : ℕ) (θ : ℝ) :
    MeasurePreserving (rotEquiv n θ) volume volume :=
  LinearIsometryEquiv.measurePreserving (rotEquiv n θ)

private lemma rotEquiv_mapsTo_ball (n : ℕ) (θ : ℝ) (r : ℝ) :
    (rotEquiv n θ) ⁻¹' Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r =
      Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r := by
  ext w
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

private lemma circle_mean_value {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : DifferentiableOn ℂ F (unitBall n))
    {a w : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hsub : Metric.ball a r ⊆ unitBall n) (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F (a + Complex.exp ((θ : ℂ) * Complex.I) • w) =
      (2 * Real.pi : ℂ) * F a := by
  simp only [Metric.mem_ball, dist_zero_right] at hw
  by_cases hw0 : w = 0
  · subst hw0
    simp only [smul_zero, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    rfl
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set R : ℝ := (1 + r / ‖w‖) / 2
    have h1_lt_R : 1 < R := by
      have hdiv : 1 < r / ‖w‖ := (one_lt_div hwnorm).mpr hw
      dsimp only [R]; linarith
    have hRw_lt_r : R * ‖w‖ < r := by
      have hdiv : R < r / ‖w‖ := by
        have : 1 < r / ‖w‖ := (one_lt_div hwnorm).mpr hw
        dsimp only [R]; linarith
      exact (lt_div_iff₀ hwnorm).mp hdiv
    set φ : ℂ → ℂ := fun ζ => F (a + ζ • w)
    have hmaps : Set.MapsTo (fun ζ : ℂ => a + ζ • w) (Metric.ball (0 : ℂ) R) (unitBall n) := by
      intro ζ hζ
      apply hsub
      simp only [Metric.mem_ball, dist_zero_right] at hζ
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc
        ‖ζ‖ * ‖w‖ < R * ‖w‖ := mul_lt_mul_of_pos_right hζ hwnorm
        _ < r := hRw_lt_r
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R) := by
      have hlin : DifferentiableOn ℂ (fun ζ : ℂ => a + ζ • w) (Metric.ball (0 : ℂ) R) :=
        ((differentiable_const a).add (differentiable_id.smul_const w)).differentiableOn
      exact hF.comp hlin hmaps
    have hcl_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball h1_lt_R
    have hdiff_cl : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) 1) := by
      refine ⟨hφ_diff.mono (Metric.ball_subset_closedBall.trans hcl_sub), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hφ_diff.continuousOn.mono hcl_sub
    have hcauchy := hdiff_cl.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
    simp only [sub_zero, circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul,
      smul_eq_mul] at hcauchy
    have hderiv_circ : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) 1) θ =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
      intro θ
      rw [deriv_circleMap]
      simp [circleMap]
    have hcauchy' : Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (Complex.exp ((θ : ℂ) * Complex.I)) =
        (2 * Real.pi * Complex.I : ℂ) * φ 0 := by
      rw [← hcauchy, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [hderiv_circ θ]
      have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    have hφ0 : φ 0 = F a := by simp [φ]
    rw [hφ0] at hcauchy'
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI_ne
    rw [hcauchy']
    ring

private lemma mean_value_ball {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : DifferentiableOn ℂ F (unitBall n))
    {a : EuclideanSpace ℂ (Fin n)} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.ball a r ⊆ unitBall n)
    (hF_int : IntegrableOn F (Metric.ball a r) volume) :
    ∫ z in Metric.ball a r, F z = (volume.real (Metric.ball a r) : ℂ) * F a := by
  have hshift_res : MeasurePreserving (fun w => a + w)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))
      (volume.restrict (Metric.ball a r)) := by
    have h1 : (fun w => a + w) ⁻¹' Metric.ball a r = Metric.ball 0 r := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℂ (Fin n))) a
    rw [← h1]
    exact hmp.restrict_preimage Metric.isOpen_ball.measurableSet
  have hshift_int : IntegrableOn (fun w => F (a + w)) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) volume :=
    (hshift_res.integrable_comp_emb (MeasurableEquiv.addLeft a).measurableEmbedding).mpr hF_int
  have hshift_eq : ∫ w in Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r, F (a + w) =
      ∫ z in Metric.ball a r, F z :=
    hshift_res.integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding F
  have hrot_res : ∀ θ : ℝ,
      MeasurePreserving (rotEquiv n θ)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r)) := by
    intro θ
    have hpre := rotEquiv_mapsTo_ball n θ r
    have hmp := (rotEquiv_measurePreserving n θ).restrict_preimage
      (s := Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) Metric.isOpen_ball.measurableSet
    rwa [hpre] at hmp
  have hrot_emb : ∀ θ : ℝ, MeasurableEmbedding (rotEquiv n θ) := fun θ =>
    (rotEquiv n θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  set I := Set.Ioo (0 : ℝ) (2 * Real.pi)
  set B := Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r
  set G : ℝ × EuclideanSpace ℂ (Fin n) → ℂ :=
    fun p => F (a + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2)
  have hG_cont : ContinuousOn G (I ×ˢ B) := by
    have hmap_cont : Continuous (fun p : ℝ × EuclideanSpace ℂ (Fin n) =>
        a + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2) := by
      fun_prop
    have hmaps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℂ (Fin n) =>
        a + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2) (I ×ˢ B) (unitBall n) := by
      intro p hp
      apply hsub
      have hp2 : ‖p.2‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hp.2
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hp2
    exact hF.continuousOn.comp hmap_cont.continuousOn hmaps
  have hG_int : Integrable G ((volume.restrict I).prod (volume.restrict B)) := by
    have hmeas : AEStronglyMeasurable G ((volume.restrict I).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hG_cont.aestronglyMeasurable (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards with θ
      exact ((hrot_res θ).integrable_comp_emb (hrot_emb θ)).mpr hshift_int
    · have hnorm_const : ∀ θ : ℝ,
          ∫ w in B, ‖G (θ, w)‖ = ∫ w in B, ‖F (a + w)‖ := by
        intro θ
        exact (hrot_res θ).integral_comp (hrot_emb θ) (fun w => ‖F (a + w)‖)
      simp_rw [hnorm_const]
      exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hfub1 : ∫ p, G p ∂((volume.restrict I).prod (volume.restrict B)) =
      (2 * Real.pi : ℂ) * ∫ z in Metric.ball a r, F z := by
    rw [integral_prod G hG_int]
    have hinner : ∀ θ : ℝ, ∫ w in B, G (θ, w) = ∫ z in Metric.ball a r, F z := by
      intro θ
      rw [← hshift_eq]
      exact (hrot_res θ).integral_comp (hrot_emb θ) (fun w => F (a + w))
    simp_rw [hinner]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), Complex.real_smul]
    push_cast
    rfl
  have hfub2 : ∫ p, G p ∂((volume.restrict I).prod (volume.restrict B)) =
      (volume.real (Metric.ball a r) : ℂ) * ((2 * Real.pi : ℂ) * F a) := by
    rw [integral_prod_symm G hG_int]
    have hinner : ∀ w ∈ B, ∫ θ in I, G (θ, w) = (2 * Real.pi : ℂ) * F a := by
      intro w hw
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact circle_mean_value hF hsub hw
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hinner, setIntegral_const,
      Complex.real_smul]
    have hvol : volume.real B = volume.real (Metric.ball a r) := by
      simp only [Measure.real, B]
      congr 1
      have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℂ (Fin n))) a
      have h1 : (fun w => a + w) ⁻¹' Metric.ball a r = Metric.ball 0 r := by
        ext w; simp [Metric.mem_ball, dist_eq_norm]
      rw [← h1]
      exact hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rw [hvol]
  have heq : (2 * Real.pi : ℂ) * ∫ z in Metric.ball a r, F z =
      (2 * Real.pi : ℂ) * ((volume.real (Metric.ball a r) : ℂ) * F a) := by
    rw [← hfub1, hfub2]
    ring
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_cast
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact mul_left_cancel₀ h2pi_ne heq

private lemma mean_value_unitBall {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF : DifferentiableOn ℂ F (unitBall n))
    (hF_int : Integrable F (ballMeasure n)) :
    ∫ z, F z ∂(ballMeasure n) = F 0 := by
  rw [integral_ballMeasure]
  have hF_int' : IntegrableOn F (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) volume :=
    (integrable_ballMeasure_iff n).mp hF_int
  have hmv := mean_value_ball hF zero_lt_one Set.Subset.rfl hF_int'
  rw [show unitBall n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 from rfl, hmv,
    Measure.real, Complex.real_smul]
  have hvol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (volume_unitBall_ne_zero n) (volume_unitBall_ne_top n)
  have hvol_ne : ((volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)).toReal : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hvol_pos
  rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hvol_ne, one_mul]

end MeanValue

section BergmanClosed

private lemma l2_cauchy_schwarz_set {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (hs : MeasurableSet s) (hs_lt : μ s < ⊤)
    {h : E → ℝ} (hh_nonneg : ∀ z ∈ s, 0 ≤ h z)
    (hint1 : IntegrableOn h s μ) (hint2 : IntegrableOn (fun z => h z ^ 2) s μ) :
    (∫ z in s, h z ∂μ) ^ 2 ≤ μ.real s * ∫ z in s, h z ^ 2 ∂μ := by
  set I₁ : ℝ := ∫ z in s, h z ∂μ
  set I₂ : ℝ := ∫ z in s, h z ^ 2 ∂μ
  set M : ℝ := μ.real s
  have hintM : IntegrableOn (fun _ : E => (1 : ℝ)) s μ := integrableOn_const hs_lt.ne
  have hM_eq : ∫ _z in s, (1 : ℝ) ∂μ = M := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hI₁_nonneg : 0 ≤ I₁ := setIntegral_nonneg hs hh_nonneg
  have hI₂_nonneg : 0 ≤ I₂ := setIntegral_nonneg hs (fun z _ => sq_nonneg _)
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * I₂ - 2 * c * I₁ + M := by
    intro c
    have hnonneg : 0 ≤ ∫ z in s, (c * h z - 1) ^ 2 ∂μ :=
      setIntegral_nonneg hs (fun z _ => sq_nonneg _)
    have hfun : (fun z => (c * h z - 1) ^ 2) =
        fun z => (c ^ 2 * h z ^ 2 - 2 * c * h z) + 1 := by
      ext z; ring
    have hsub_int : IntegrableOn (fun z => c ^ 2 * h z ^ 2 - 2 * c * h z) s μ :=
      (hint2.const_mul (c ^ 2)).sub (hint1.const_mul (2 * c))
    have hexpand : ∫ z in s, (c * h z - 1) ^ 2 ∂μ = c ^ 2 * I₂ - 2 * c * I₁ + M := by
      rw [hfun, integral_add hsub_int hintM,
        integral_sub (hint2.const_mul (c ^ 2)) (hint1.const_mul (2 * c)),
        integral_const_mul, integral_const_mul, hM_eq]
    linarith
  rcases eq_or_lt_of_le hI₂_nonneg with hI₂_eq | hI₂_pos
  · have hI₁_eq : I₁ = 0 := by
      by_contra hne
      have hI₁_pos : 0 < I₁ := lt_of_le_of_ne hI₁_nonneg (Ne.symm hne)
      have h := hquad ((M + 1) / I₁)
      rw [← hI₂_eq, mul_zero, zero_sub] at h
      have hsimpl : 2 * ((M + 1) / I₁) * I₁ = 2 * (M + 1) := by field_simp
      linarith
    rw [hI₁_eq, ← hI₂_eq]
    norm_num
  · have h := hquad (I₁ / I₂)
    have hsimpl : (I₁ / I₂) ^ 2 * I₂ - 2 * (I₁ / I₂) * I₁ + M = M - I₁ ^ 2 / I₂ := by
      field_simp; ring
    rw [hsimpl] at h
    have hdiv : I₁ ^ 2 / I₂ ≤ M := by linarith
    have hmul := (div_le_iff₀ hI₂_pos).mp hdiv
    linarith

private lemma bergman_point_bound {n : ℕ} {H : EuclideanSpace ℂ (Fin n) → ℂ}
    {h : Lp ℂ 2 (ballMeasure n)}
    (hH : DifferentiableOn ℂ H (unitBall n)) (hEq : h =ᵐ[ballMeasure n] H)
    {a : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball a r ⊆ unitBall n) :
    ‖H a‖ ≤ Real.sqrt ((volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))⁻¹ *
      volume.real (unitBall n)) * ‖h‖ := by
  have hH_memLp : MemLp H 2 (ballMeasure n) := (Lp.memLp h).ae_eq hEq
  have hH_int_ballM : Integrable H (ballMeasure n) := hH_memLp.integrable one_le_two
  have hH_int_unit : IntegrableOn H (unitBall n) volume :=
    (integrable_ballMeasure_iff n).mp hH_int_ballM
  have hH_int_ball : IntegrableOn H (Metric.ball a r) volume := hH_int_unit.mono_set hsub
  have hH_sq_ballM : Integrable (fun z => ‖H z‖ ^ 2) (ballMeasure n) :=
    hH_memLp.integrable_norm_pow (by norm_num)
  have hH_sq_unit : IntegrableOn (fun z => ‖H z‖ ^ 2) (unitBall n) volume :=
    (integrable_ballMeasure_iff n).mp hH_sq_ballM
  have hH_sq_ball : IntegrableOn (fun z => ‖H z‖ ^ 2) (Metric.ball a r) volume :=
    hH_sq_unit.mono_set hsub
  have hmv := mean_value_ball hH hr hsub hH_int_ball
  have hvol_eq : volume.real (Metric.ball a r) =
      volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) := by
    simp only [Measure.real]
    congr 1
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℂ (Fin n))) a
    have h1 : (fun w => a + w) ⁻¹' Metric.ball a r = Metric.ball 0 r := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [← h1]
    exact (hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet).symm
  have hvol_pos : 0 < volume.real (Metric.ball a r) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume a hr)) measure_ball_lt_top.ne
  have hnorm_mv : volume.real (Metric.ball a r) * ‖H a‖ ≤ ∫ z in Metric.ball a r, ‖H z‖ := by
    have h1 : ‖(volume.real (Metric.ball a r) : ℂ) * H a‖ =
        volume.real (Metric.ball a r) * ‖H a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hvol_pos)]
    rw [← h1, ← hmv]
    exact norm_integral_le_integral_norm _
  have hcs := l2_cauchy_schwarz_set Metric.isOpen_ball.measurableSet measure_ball_lt_top
    (fun z _ => norm_nonneg (H z)) hH_int_ball.norm hH_sq_ball
  have hsq1 : (volume.real (Metric.ball a r)) ^ 2 * ‖H a‖ ^ 2 ≤
      volume.real (Metric.ball a r) * ∫ z in Metric.ball a r, ‖H z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hnorm_mv 2
    rw [mul_pow] at h1
    exact h1.trans hcs
  have hsq2 : volume.real (Metric.ball a r) * ‖H a‖ ^ 2 ≤ ∫ z in Metric.ball a r, ‖H z‖ ^ 2 := by
    nlinarith
  have hsq3 : ∫ z in Metric.ball a r, ‖H z‖ ^ 2 ≤ ∫ z in unitBall n, ‖H z‖ ^ 2 :=
    setIntegral_mono_set hH_sq_unit (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hnorm_h : ∫ z in unitBall n, ‖H z‖ ^ 2 = volume.real (unitBall n) * ‖h‖ ^ 2 := by
    have h1 : ‖h‖ ^ 2 = ∫ z, ‖H z‖ ^ 2 ∂(ballMeasure n) := by
      rw [norm_sq_L2_eq_integral n h]
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [h1, integral_ballMeasure, smul_eq_mul, Measure.real]
    have hvol_unit_pos : 0 < (volume (unitBall n)).toReal :=
      ENNReal.toReal_pos (volume_unitBall_ne_zero n) (volume_unitBall_ne_top n)
    field_simp
  have hsq4 : ‖H a‖ ^ 2 ≤
      ((volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))⁻¹ *
        volume.real (unitBall n)) * ‖h‖ ^ 2 := by
    rw [← hvol_eq]
    have hle : volume.real (Metric.ball a r) * ‖H a‖ ^ 2 ≤ volume.real (unitBall n) * ‖h‖ ^ 2 := by
      linarith
    have hdiv := (le_div_iff₀ hvol_pos).mpr (by linarith : ‖H a‖ ^ 2 * volume.real (Metric.ball a r) ≤
      volume.real (unitBall n) * ‖h‖ ^ 2)
    calc
      ‖H a‖ ^ 2 ≤ volume.real (unitBall n) * ‖h‖ ^ 2 / volume.real (Metric.ball a r) := hdiv
      _ = ((volume.real (Metric.ball a r))⁻¹ * volume.real (unitBall n)) * ‖h‖ ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq4
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

private lemma fderiv_diff_bound {n : ℕ} {F₁ F₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ (unitBall n)) (hF₂ : DifferentiableOn ℂ F₂ (unitBall n))
    {a : EuclideanSpace ℂ (Fin n)} {δ M : ℝ} (hδ : 0 < δ)
    (hball : Metric.closedBall a (2 * δ) ⊆ unitBall n)
    (hM : ∀ w ∈ Metric.closedBall a (2 * δ), ‖F₁ w - F₂ w‖ ≤ M)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball a δ) :
    ‖fderiv ℂ F₁ z - fderiv ℂ F₂ z‖ ≤ (2 * (n : ℝ) / δ) * M := by
  have hM_nonneg : 0 ≤ M := by
    have ha : a ∈ Metric.closedBall a (2 * δ) := Metric.mem_closedBall_self (by positivity)
    exact (norm_nonneg _).trans (hM a ha)
  have hz_unit : z ∈ unitBall n :=
    hball (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
  have hF₁_at : DifferentiableAt ℂ F₁ z := hF₁.differentiableAt (Metric.isOpen_ball.mem_nhds hz_unit)
  have hF₂_at : DifferentiableAt ℂ F₂ z := hF₂.differentiableAt (Metric.isOpen_ball.mem_nhds hz_unit)
  have hcoord : ∀ j : Fin n,
      ‖(fderiv ℂ F₁ z - fderiv ℂ F₂ z) (EuclideanSpace.single j (1 : ℂ))‖ ≤ M / (δ / 2) := by
    intro j
    set e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    set φ : ℂ → ℂ := fun w => (F₁ - F₂) (z + w • e)
    have hmaps : Set.MapsTo (fun w : ℂ => z + w • e) (Metric.ball (0 : ℂ) (3 * δ / 4)) (unitBall n) := by
      intro w hw
      apply hball
      simp only [Metric.mem_ball, dist_zero_right] at hw
      simp only [Metric.mem_ball, dist_eq_norm] at hz
      simp only [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖z + w • e - a‖ = ‖(z - a) + w • e‖ := by abel_nf
        _ ≤ ‖z - a‖ + ‖w • e‖ := norm_add_le _ _
        _ = ‖z - a‖ + ‖w‖ := by rw [norm_smul, he_norm, mul_one]
        _ ≤ 2 * δ := by linarith
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) (3 * δ / 4)) := by
      have hlin : DifferentiableOn ℂ (fun w : ℂ => z + w • e) (Metric.ball (0 : ℂ) (3 * δ / 4)) :=
        ((differentiable_const z).add (differentiable_id.smul_const e)).differentiableOn
      exact (hF₁.sub hF₂).comp hlin hmaps
    have hcl_sub : Metric.closedBall (0 : ℂ) (δ / 2) ⊆ Metric.ball (0 : ℂ) (3 * δ / 4) :=
      Metric.closedBall_subset_ball (by linarith)
    have hcderiv_eq : Complex.cderiv (δ / 2) φ 0 = deriv φ 0 :=
      Complex.cderiv_eq_deriv Metric.isOpen_ball hφ_diff (by linarith) hcl_sub
    have hderiv_val : deriv φ 0 = (fderiv ℂ F₁ z - fderiv ℂ F₂ z) e := by
      have h1 : HasFDerivAt (F₁ - F₂) (fderiv ℂ F₁ z - fderiv ℂ F₂ z) ((fun w : ℂ => z + w • e) 0) := by
        simpa using hF₁_at.hasFDerivAt.sub hF₂_at.hasFDerivAt
      have h2 : HasDerivAt (fun w : ℂ => z + w • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add z
      have h3 : HasDerivAt φ ((fderiv ℂ F₁ z - fderiv ℂ F₂ z) e) 0 := h1.comp_hasDerivAt 0 h2
      exact h3.deriv
    rw [← hderiv_val, ← hcderiv_eq]
    apply Complex.norm_cderiv_le (by linarith)
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    apply hM
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    simp only [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖z + w • e - a‖ = ‖(z - a) + w • e‖ := by abel_nf
      _ ≤ ‖z - a‖ + ‖w • e‖ := norm_add_le _ _
      _ = ‖z - a‖ + ‖w‖ := by rw [norm_smul, he_norm, mul_one]
      _ ≤ 2 * δ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hv_decomp : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖(fderiv ℂ F₁ z - fderiv ℂ F₂ z) v‖
        = ‖∑ j : Fin n, v j • (fderiv ℂ F₁ z - fderiv ℂ F₂ z) (EuclideanSpace.single j (1 : ℂ))‖ := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    _ ≤ ∑ j : Fin n, ‖v j • (fderiv ℂ F₁ z - fderiv ℂ F₂ z) (EuclideanSpace.single j (1 : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (‖v‖ * (M / (δ / 2))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      have hvi : ‖v j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
      exact mul_le_mul hvi (hcoord j) (norm_nonneg _) (norm_nonneg _)
    _ = (2 * (n : ℝ) / δ) * M * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

private lemma isClosed_bergmanSubspace (n : ℕ) :
    IsClosed (bergmanSubspace n : Set (Lp ℂ 2 (ballMeasure n))) := by
  apply IsSeqClosed.isClosed
  intro u g hu hlim
  have hF_exists : ∀ k, ∃ F : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ F (unitBall n) ∧ u k =ᵐ[ballMeasure n] F := hu
  choose F hF_diff hF_ae using hF_exists
  have hu_cauchy : CauchySeq u := hlim.cauchySeq
  have hF_unif_cauchy : ∀ R : ℝ, 0 ≤ R → R < 1 →
      UniformCauchySeqOn F Filter.atTop (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R) := by
    intro R hR0 hR1
    set r : ℝ := (1 - R) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    set C : ℝ := Real.sqrt ((volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r))⁻¹ *
      volume.real (unitBall n))
    have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_cauchy (ε / (C + 1)) hε'
    refine ⟨N, fun k hk m hm z hz => ?_⟩
    have hsub : Metric.ball z r ⊆ unitBall n := by
      intro w hw
      simp only [Metric.mem_closedBall, dist_zero_right] at hz
      simp only [Metric.mem_ball, dist_eq_norm] at hw
      simp only [unitBall, Metric.mem_ball, dist_zero_right]
      calc
        ‖w‖ = ‖(w - z) + z‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < r + R := by linarith
        _ < 1 := by dsimp only [r]; linarith
    have hae_sub : u k - u m =ᵐ[ballMeasure n] fun w => F k w - F m w := by
      filter_upwards [Lp.coeFn_sub (u k) (u m), hF_ae k, hF_ae m] with w hsub' hk' hm'
      simp only [Pi.sub_apply] at hsub'
      rw [hsub', hk', hm']
    have hbd := bergman_point_bound ((hF_diff k).sub (hF_diff m)) hae_sub hr_pos hsub
    have hdist : ‖u k - u m‖ < ε / (C + 1) := by
      simpa [dist_eq_norm] using hN k hk m hm
    rw [dist_eq_norm]
    calc
      ‖F k z - F m z‖ ≤ C * ‖u k - u m‖ := hbd
      _ ≤ (C + 1) * ‖u k - u m‖ := by
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  set Flim : EuclideanSpace ℂ (Fin n) → ℂ := fun z => Filter.limUnder Filter.atTop (fun k => F k z)
  have hF_tendsto_pt : ∀ z ∈ unitBall n,
      Filter.Tendsto (fun k => F k z) Filter.atTop (nhds (Flim z)) := by
    intro z hz
    simp only [unitBall, Metric.mem_ball, dist_zero_right] at hz
    have hc := (hF_unif_cauchy ‖z‖ (norm_nonneg z) hz).cauchySeq
      (by simp : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ‖z‖)
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  have hFlim_diff : DifferentiableOn ℂ Flim (unitBall n) := by
    intro a ha
    have ha_norm : ‖a‖ < 1 := by simpa [unitBall, Metric.mem_ball, dist_zero_right] using ha
    set δ : ℝ := (1 - ‖a‖) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    set R : ℝ := ‖a‖ + 2 * δ
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    have hR1 : R < 1 := by dsimp only [R, δ]; linarith
    have hball_sub_R : Metric.closedBall a (2 * δ) ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R := by
      intro w hw
      simp only [Metric.mem_closedBall, dist_eq_norm] at hw
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖w‖ = ‖(w - a) + a‖ := by abel_nf
        _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ R := by dsimp only [R]; linarith
    have hball_sub_unit : Metric.closedBall a (2 * δ) ⊆ unitBall n :=
      hball_sub_R.trans (Metric.closedBall_subset_ball hR1)
    have hF_cauchy_ball : UniformCauchySeqOn F Filter.atTop (Metric.closedBall a (2 * δ)) :=
      (hF_unif_cauchy R hR0 hR1).mono hball_sub_R
    have hfderiv_cauchy : UniformCauchySeqOn (fun k z => fderiv ℂ (F k) z) Filter.atTop
        (Metric.ball a δ) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hC_pos : 0 < (2 * (n : ℝ) / δ) + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF_cauchy_ball
        (ε / ((2 * (n : ℝ) / δ) + 1)) (div_pos hε hC_pos)
      refine ⟨N, fun k hk m hm z hz => ?_⟩
      have hM : ∀ w ∈ Metric.closedBall a (2 * δ), ‖F k w - F m w‖ ≤ ε / ((2 * (n : ℝ) / δ) + 1) := by
        intro w hw
        exact le_of_lt (by simpa [dist_eq_norm] using hN k hk m hm w hw)
      have hbd := fderiv_diff_bound (hF_diff k) (hF_diff m) hδ_pos hball_sub_unit hM hz
      rw [dist_eq_norm]
      calc
        ‖fderiv ℂ (F k) z - fderiv ℂ (F m) z‖
            ≤ (2 * (n : ℝ) / δ) * (ε / ((2 * (n : ℝ) / δ) + 1)) := hbd
        _ < ((2 * (n : ℝ) / δ) + 1) * (ε / ((2 * (n : ℝ) / δ) + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC_pos)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
    set g' : EuclideanSpace ℂ (Fin n) → (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) :=
      fun z => Filter.limUnder Filter.atTop (fun k => fderiv ℂ (F k) z)
    have hfderiv_tendsto : TendstoUniformlyOn (fun k z => fderiv ℂ (F k) z) g' Filter.atTop
        (Metric.ball a δ) := by
      rw [tendstoUniformlyOn_iff_tendsto]
      have hpt : ∀ z ∈ Metric.ball a δ,
          Filter.Tendsto (fun k => fderiv ℂ (F k) z) Filter.atTop (nhds (g' z)) := by
        intro z hz
        exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hfderiv_cauchy.cauchySeq hz))
      exact (tendstoUniformlyOn_iff_tendsto.mp
        (hfderiv_cauchy.tendstoUniformlyOn_of_tendsto hpt))
    have hhas : HasFDerivAt Flim (g' a) a := by
      refine hasFDerivAt_of_tendstoUniformlyOn (f := F) Metric.isOpen_ball hfderiv_tendsto ?_ ?_
        (Metric.mem_ball_self hδ_pos)
      · intro k z hz
        have hz_unit : z ∈ unitBall n :=
          hball_sub_unit (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
        exact ((hF_diff k).differentiableAt (Metric.isOpen_ball.mem_nhds hz_unit)).hasFDerivAt
      · intro z hz
        have hz_unit : z ∈ unitBall n :=
          hball_sub_unit (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
        exact hF_tendsto_pt z hz_unit
    exact hhas.differentiableAt.differentiableWithinAt
  have hFlim_ae : g =ᵐ[ballMeasure n] Flim := by
    have htim : TendstoInMeasure (ballMeasure n) (fun k => (u k : EuclideanSpace ℂ (Fin n) → ℂ))
        Filter.atTop (g : EuclideanSpace ℂ (Fin n) → ℂ) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
        (fun k => Lp.aestronglyMeasurable (u k)) (Lp.aestronglyMeasurable g) ?_
      have hnorm0 : Filter.Tendsto (fun k => ‖u k - g‖) Filter.atTop (nhds 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
      have heLp_eq : ∀ k, eLpNorm (u k - g : EuclideanSpace ℂ (Fin n) → ℂ) 2 (ballMeasure n) =
          ENNReal.ofReal ‖u k - g‖ := by
        intro k
        have h1 : eLpNorm (u k - g : EuclideanSpace ℂ (Fin n) → ℂ) 2 (ballMeasure n) =
            eLpNorm ((u k - g : Lp ℂ 2 (ballMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ) 2 (ballMeasure n) :=
          eLpNorm_congr_ae (Lp.coeFn_sub (u k) g).symm
        rw [h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      simp_rw [heLp_eq]
      have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
      rw [ENNReal.ofReal_zero] at hof
      exact hof
    obtain ⟨ns, hns_mono, hns_ae⟩ := htim.exists_seq_tendsto_ae
    have hall_ae : ∀ᵐ z ∂(ballMeasure n), ∀ k, u (ns k) z = F (ns k) z :=
      ae_all_iff.mpr (fun k => hF_ae (ns k))
    filter_upwards [hns_ae, hall_ae, ae_mem_unitBall n] with z hz_lim hz_eq hz_ball
    have h1 : Filter.Tendsto (fun k => F (ns k) z) Filter.atTop (nhds (g z)) := by
      simpa [hz_eq] using hz_lim
    have h2 : Filter.Tendsto (fun k => F (ns k) z) Filter.atTop (nhds (Flim z)) :=
      (hF_tendsto_pt z hz_ball).comp hns_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  exact ⟨Flim, hFlim_diff, hFlim_ae⟩

private lemma existsUnique_bergmanProjection (n : ℕ) :
    ∃! P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n), IsBergmanProjection P := by
  have : CompleteSpace (bergmanSubspace n) := (isClosed_bergmanSubspace n).completeSpace_coe
  refine ⟨(bergmanSubspace n).starProjection, ?_, ?_⟩
  · refine ⟨fun g => Submodule.starProjection_apply_mem (bergmanSubspace n) g, ?_⟩
    intro g u hu
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := bergmanSubspace n) g
    exact (Submodule.mem_orthogonal (bergmanSubspace n) _).mp horth u hu
  · intro P' ⟨hP'_mem, hP'_orth⟩
    apply ContinuousLinearMap.ext
    intro g
    set d := P' g - (bergmanSubspace n).starProjection g
    have hd_mem : d ∈ bergmanSubspace n :=
      (bergmanSubspace n).sub_mem (hP'_mem g)
        (Submodule.starProjection_apply_mem (bergmanSubspace n) g)
    have h1 : @inner ℂ _ _ d (g - P' g) = 0 := hP'_orth g d hd_mem
    have h2 : @inner ℂ _ _ d (g - (bergmanSubspace n).starProjection g) = 0 := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := bergmanSubspace n) g
      exact (Submodule.mem_orthogonal (bergmanSubspace n) _).mp horth d hd_mem
    have hdd : @inner ℂ _ _ d d = 0 := by
      have heq : d = (g - (bergmanSubspace n).starProjection g) - (g - P' g) := by
        dsimp only [d]; abel
      conv_lhs => rhs; rw [heq]
      rw [inner_sub_right, h2, h1, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdd)

end BergmanClosed

section ProjectionIdentity

private lemma constLp_coeFn (n : ℕ) (c : ℂ) :
    constLp n c =ᵐ[ballMeasure n] fun _ => c := by
  unfold constLp
  exact MemLp.coeFn_toLp _

private lemma constLp_mem_bergman (n : ℕ) (c : ℂ) :
    constLp n c ∈ bergmanSubspace n :=
  ⟨fun _ => c, differentiableOn_const c, constLp_coeFn n c⟩

private lemma conjLp_coeFn {n : ℕ} (g : Lp ℂ 2 (ballMeasure n)) :
    conjLp g =ᵐ[ballMeasure n] fun z => starRingEnd ℂ (g z) := by
  unfold conjLp
  exact MemLp.coeFn_toLp _

private lemma bergmanProjection_conj {n : ℕ}
    {P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n)}
    (hP : IsBergmanProjection P)
    {h : Lp ℂ 2 (ballMeasure n)} {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : DifferentiableOn ℂ H (unitBall n)) (hEq : h =ᵐ[ballMeasure n] H) :
    P (conjLp h) = constLp n (starRingEnd ℂ (H 0)) := by
  set w := constLp n (starRingEnd ℂ (H 0))
  have hw_mem : w ∈ bergmanSubspace n := constLp_mem_bergman n _
  have horth_w : ∀ u ∈ bergmanSubspace n, @inner ℂ _ _ u (conjLp h - w) = 0 := by
    rintro u ⟨U, hU, hU_ae⟩
    rw [inner_sub_right]
    have hU_memLp : MemLp U 2 (ballMeasure n) := (Lp.memLp u).ae_eq hU_ae
    have hH_memLp : MemLp H 2 (ballMeasure n) := (Lp.memLp h).ae_eq hEq
    have hUH_int : Integrable (fun z => U z * H z) (ballMeasure n) :=
      hU_memLp.integrable_mul hH_memLp
    have hU_int : Integrable U (ballMeasure n) := hU_memLp.integrable one_le_two
    have h1 : @inner ℂ _ _ u (conjLp h) = starRingEnd ℂ (U 0) * starRingEnd ℂ (H 0) := by
      rw [L2.inner_def]
      have hae : (fun z => @inner ℂ _ _ (u z) (conjLp h z)) =ᵐ[ballMeasure n]
          fun z => starRingEnd ℂ (U z * H z) := by
        filter_upwards [hU_ae, conjLp_coeFn h, hEq] with z hUz hch hHz
        rw [RCLike.inner_apply, hch, hUz, hHz, map_mul, mul_comm]
      have hUH_diff : DifferentiableOn ℂ (fun z => U z * H z) (unitBall n) := hU.mul hH
      rw [integral_congr_ae hae, integral_conj, mean_value_unitBall hUH_diff hUH_int, map_mul]
    have h2 : @inner ℂ _ _ u w = starRingEnd ℂ (U 0) * starRingEnd ℂ (H 0) := by
      rw [L2.inner_def]
      have hae : (fun z => @inner ℂ _ _ (u z) (w z)) =ᵐ[ballMeasure n]
          fun z => starRingEnd ℂ (U z) * starRingEnd ℂ (H 0) := by
        filter_upwards [hU_ae, constLp_coeFn n (starRingEnd ℂ (H 0))] with z hUz hwz
        rw [RCLike.inner_apply, hwz, hUz, mul_comm]
      rw [integral_congr_ae hae, integral_mul_const, integral_conj, mean_value_unitBall hU hU_int]
    rw [h1, h2, sub_self]
  set d := P (conjLp h) - w
  have hd_mem : d ∈ bergmanSubspace n :=
    (bergmanSubspace n).sub_mem (hP.1 (conjLp h)) hw_mem
  have hdd : @inner ℂ _ _ d d = 0 := by
    have heq : d = (conjLp h - w) - (conjLp h - P (conjLp h)) := by
      dsimp only [d]; abel
    conv_lhs => rhs; rw [heq]
    rw [inner_sub_right, horth_w d hd_mem, hP.2 (conjLp h) d hd_mem, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdd)

private lemma bergmanProjection_eval_zero {n : ℕ}
    {P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n)}
    (hP : IsBergmanProjection P)
    (g : Lp ℂ 2 (ballMeasure n))
    {H : EuclideanSpace ℂ (Fin n) → ℂ}
    (hH : DifferentiableOn ℂ H (unitBall n)) (hEq : P g =ᵐ[ballMeasure n] H) :
    H 0 = ∫ z, g z ∂(ballMeasure n) := by
  have hH_int : Integrable H (ballMeasure n) :=
    ((Lp.memLp (P g)).ae_eq hEq).integrable one_le_two
  have h1 : H 0 = @inner ℂ _ _ (constLp n 1) (P g) := by
    rw [← mean_value_unitBall hH hH_int, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [constLp_coeFn n 1, hEq] with z h1z hHz
    rw [RCLike.inner_apply, h1z, hHz, map_one, mul_one]
  have h2 : @inner ℂ _ _ (constLp n 1) (P g) = @inner ℂ _ _ (constLp n 1) g := by
    have horth := hP.2 g (constLp n 1) (constLp_mem_bergman n 1)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have h3 : @inner ℂ _ _ (constLp n 1) g = ∫ z, g z ∂(ballMeasure n) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [constLp_coeFn n 1] with z h1z
    rw [RCLike.inner_apply, h1z, map_one, mul_one]
  rw [h1, h2, h3]

private lemma projection_identity {n : ℕ}
    {P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n)}
    (hP : IsBergmanProjection P)
    (g : Lp ℂ 2 (ballMeasure n)) :
    P g - constLp n (∫ z, g z ∂(ballMeasure n)) = P (g - conjLp (P (conjLp g))) := by
  obtain ⟨H, hH_diff, hH_ae⟩ := hP.1 (conjLp g)
  have hH0 : H 0 = ∫ z, conjLp g z ∂(ballMeasure n) :=
    bergmanProjection_eval_zero hP (conjLp g) hH_diff hH_ae
  have hconjH0 : starRingEnd ℂ (H 0) = ∫ z, g z ∂(ballMeasure n) := by
    rw [hH0, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [conjLp_coeFn g] with z hz
    rw [hz, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hproj : P (conjLp (P (conjLp g))) = constLp n (∫ z, g z ∂(ballMeasure n)) := by
    rw [bergmanProjection_conj hP hH_diff hH_ae, hconjH0]
  rw [map_sub, hproj]

end ProjectionIdentity

end OMA.P_mo_472830

theorem OMA.solution : type_of% @OMA.S_mo_472830.main := by
  intro n _
  refine ⟨OMA.P_mo_472830.existsUnique_bergmanProjection n, ?_⟩
  intro P hP a φ _ _ f hf
  dsimp only
  set g : Lp ℂ 2 (ballMeasure n) :=
    (hf.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).toLp (f ∘ φ)
  have hg_ae : g =ᵐ[ballMeasure n] f ∘ φ := MemLp.coeFn_toLp _
  have hberezin : ∫ z, g z ∂(ballMeasure n) = ∫ z, f (φ z) ∂(ballMeasure n) :=
    integral_congr_ae hg_ae
  have hid : P g - constLp n (∫ z, f (φ z) ∂(ballMeasure n)) =
      P (g - conjLp (P (conjLp g))) := by
    rw [← hberezin]
    exact OMA.P_mo_472830.projection_identity hP g
  refine ⟨hid, ?_⟩
  intro p
  rw [← hid]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (P g) (constLp n (∫ z, f (φ z) ∂(ballMeasure n))),
    OMA.P_mo_472830.constLp_coeFn n (∫ z, f (φ z) ∂(ballMeasure n))] with z hsub hc
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hc]
