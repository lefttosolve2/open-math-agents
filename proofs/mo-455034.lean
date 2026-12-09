import OMAStatements.S_mo_455034
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_455034
open MeasureTheory Filter Set

private def ball5 : Set (Eucl 5) := Metric.ball 0 1

private noncomputable def muB : Measure (Eucl 5) := volume.restrict ball5

private noncomputable def volB : ℝ := (volume ball5).toReal

private noncomputable def c5 : ℝ := 5 * volB

private theorem ball5_meas : MeasurableSet ball5 := measurableSet_ball

private theorem volume_ball5_lt_top : volume ball5 < ⊤ := measure_ball_lt_top

private theorem isFiniteMeasure_muB : IsFiniteMeasure muB :=
  ⟨by simpa [muB] using volume_ball5_lt_top⟩

private theorem volB_pos : 0 < volB :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Eucl 5) zero_lt_one).ne'
    volume_ball5_lt_top.ne

private theorem c5_pos : 0 < c5 :=
  mul_pos (by norm_num) volB_pos

private theorem norm_sq_eucl {N : ℕ} (x : Eucl N) : ‖x‖ ^ 2 = ∑ i : Fin N, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sq_abs]

private theorem hasFDerivAt_norm_sq_eucl {N : ℕ} (x : Eucl N) :
    HasFDerivAt (fun y : Eucl N => ∑ i : Fin N, y i ^ 2)
      (∑ i : Fin N, (2 * x i) • (EuclideanSpace.proj i : Eucl N →L[ℝ] ℝ)) x := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun y : Eucl N => y i ^ 2)
        ((2 * x i) • (EuclideanSpace.proj i : Eucl N →L[ℝ] ℝ)) x := by
    intro i _
    have hp : HasFDerivAt (fun y : Eucl N => y i)
        (EuclideanSpace.proj i : Eucl N →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Eucl N →L[ℝ] ℝ).hasFDerivAt
    simpa [pow_one, smul_eq_mul] using hp.pow 2
  exact HasFDerivAt.fun_sum h

private theorem ball5_isBoundedCmDomain : IsBoundedCmDomain 5 2 ball5 := by
  refine ⟨by norm_num, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_,
    Metric.isBounded_ball, ?_⟩
  · exact (convex_ball (0 : Eucl 5) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  · intro x hx
    have hfr : frontier ball5 = Metric.sphere (0 : Eucl 5) 1 :=
      frontier_ball (0 : Eucl 5) one_ne_zero
    have hnx : ‖x‖ = 1 := by simpa [hfr, dist_zero_right] using hx
    refine ⟨univ, fun y => (∑ i : Fin 5, y i ^ 2) - 1, isOpen_univ, mem_univ x, ?_, ?_, ?_, ?_⟩
    · have hc : ContDiff ℝ (2 : ℕ) (fun y : Eucl 5 => (∑ i : Fin 5, y i ^ 2) - 1) :=
        (ContDiff.sum (fun i _ =>
          ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).contDiff).pow 2)).sub contDiff_const
      exact hc.contDiffOn
    · have hd : HasFDerivAt (fun y : Eucl 5 => (∑ i : Fin 5, y i ^ 2) - 1)
          (∑ i : Fin 5, (2 * x i) • (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ)) x := by
        simpa using (hasFDerivAt_norm_sq_eucl x).sub_const (1 : ℝ)
      intro h0
      have hval : (fderiv ℝ (fun y : Eucl 5 => (∑ i : Fin 5, y i ^ 2) - 1) x) x = 2 := by
        rw [hd.fderiv]
        simp only [sum_apply, smul_apply, smul_eq_mul]
        change ∑ i : Fin 5, 2 * x i * x i = 2
        have hsum : ∑ i : Fin 5, 2 * x i * x i = 2 * ∑ i : Fin 5, x i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum, ← norm_sq_eucl, hnx]
        norm_num
      rw [h0, zero_apply] at hval
      norm_num at hval
    · ext y
      simp only [ball5, mem_inter_iff, mem_univ, and_true, Metric.mem_ball, dist_zero_right,
        mem_ofPred_eq, true_and, ← norm_sq_eucl, sub_neg]
      constructor
      · intro hy
        nlinarith [norm_nonneg y]
      · intro hy
        nlinarith [norm_nonneg y]
    · ext y
      simp only [hfr, mem_inter_iff, mem_univ, and_true, Metric.mem_sphere, dist_zero_right,
        mem_ofPred_eq, true_and, ← norm_sq_eucl, sub_eq_zero]
      constructor
      · intro hy
        rw [hy, one_pow]
      · intro hy
        nlinarith [norm_nonneg y]

private theorem volume_ball5_radius (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Eucl 5) r) = ENNReal.ofReal (volB * r ^ 5) := by
  have h1 := Measure.addHaar_ball (volume : Measure (Eucl 5)) (0 : Eucl 5) hr
  have hfin : Module.finrank ℝ (Eucl 5) = 5 := by simp
  rw [hfin] at h1
  change volume (Metric.ball (0 : Eucl 5) r) = ENNReal.ofReal (r ^ 5) * volume ball5 at h1
  rw [h1, mul_comm, ← ENNReal.ofReal_toReal volume_ball5_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

private theorem volume_closedBall5_radius (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Eucl 5) r) = ENNReal.ofReal (volB * r ^ 5) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball (volume : Measure (Eucl 5)) (0 : Eucl 5) r,
    volume_ball5_radius r hr]

private theorem map_norm_muB :
    Measure.map (fun x : Eucl 5 => ‖x‖) muB =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal (c5 * r ^ 4)) := by
  let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
  let _ : IsFiniteMeasure (Measure.map (fun x : Eucl 5 => ‖x‖) muB) :=
    Measure.isFiniteMeasure_map muB (fun x : Eucl 5 => ‖x‖)
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  set a' : ℝ := max 0 (min 1 a)
  set b' : ℝ := max 0 (min 1 b)
  have ha0 : 0 ≤ a' := le_max_left _ _
  have hb0 : 0 ≤ b' := le_max_left _ _
  have ha1 : a' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab.le)
  have hlhs : muB ((fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b) =
      ENNReal.ofReal (volB * (b' ^ 5 - a' ^ 5)) := by
    rw [muB, Measure.restrict_apply (measurableSet_Ioc.preimage continuous_norm.measurable)]
    by_cases hcase : b ≤ 0 ∨ 1 ≤ a
    · have hnull : volume (((fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b) ∩ ball5) = 0 := by
        refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : Eucl 5))
        simp only [ball5, mem_inter_iff, mem_preimage, mem_Ioc, Metric.mem_ball,
          dist_zero_right, mem_singleton_iff] at hx ⊢
        rcases hx with ⟨⟨hax, hxb⟩, hx1⟩
        rcases hcase with hb | ha
        · exact norm_eq_zero.mp (le_antisymm (hxb.trans hb) (norm_nonneg x))
        · linarith
      have heq : a' = b' := by
        rcases hcase with hb | ha
        · have h1 : a' = 0 := max_eq_left ((min_le_right _ _).trans (hab.le.trans hb))
          have h2 : b' = 0 := max_eq_left ((min_le_right _ _).trans hb)
          rw [h1, h2]
        · have h1 : a' = 1 := by simp [a', min_eq_left ha]
          have h2 : b' = 1 := by simp [b', min_eq_left (ha.trans hab.le)]
          rw [h1, h2]
      simp [hnull, heq]
    · have hbpos : 0 < b := by
        by_contra h
        exact hcase (Or.inl (le_of_not_gt h))
      have halt1 : a < 1 := by
        by_contra h
        exact hcase (Or.inr (le_of_not_gt h))
      have ha_eq : a' = max 0 a := by simp [a', min_eq_right halt1.le]
      have hb_eq : b' = min 1 b := max_eq_right (le_min zero_le_one hbpos.le)
      by_cases hb1 : b < 1
      · have hset : (((fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b) ∩ ball5 : Set (Eucl 5)) =ᵐ[volume]
            (Metric.closedBall (0 : Eucl 5) b' \ Metric.closedBall (0 : Eucl 5) a' :
              Set (Eucl 5)) := by
          have h0 : ∀ᵐ x : Eucl 5 ∂volume, x ≠ 0 := by simp [ae_iff]
          filter_upwards [h0] with x hx0
          have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          change (x ∈ (fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b ∩ ball5) =
            (x ∈ Metric.closedBall (0 : Eucl 5) b' \ Metric.closedBall (0 : Eucl 5) a')
          refine propext ?_
          simp only [ball5, ha_eq, hb_eq, min_eq_right hb1.le, mem_inter_iff, mem_preimage,
            mem_Ioc, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, Set.mem_sdiff,
            not_le, max_lt_iff]
          exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h2, hxp, h1⟩,
            fun ⟨h2, _, h1⟩ => ⟨⟨h1, h2⟩, lt_of_le_of_lt h2 hb1⟩⟩
        rw [measure_congr hset, measure_sdiff (Metric.closedBall_subset_closedBall hab')
          measurableSet_closedBall.nullMeasurableSet
          (measure_closedBall_lt_top (x := (0 : Eucl 5)) (r := a')).ne,
          volume_closedBall5_radius b' hb0, volume_closedBall5_radius a' ha0,
          ← ENNReal.ofReal_sub _ (mul_nonneg volB_pos.le (by positivity)), mul_sub]
      · have h1b : 1 ≤ b := le_of_not_gt hb1
        have hbp : b' = 1 := by rw [hb_eq, min_eq_left h1b]
        have hset' : (((fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b) ∩ ball5 : Set (Eucl 5)) =ᵐ[volume]
            (Metric.ball (0 : Eucl 5) 1 \ Metric.closedBall (0 : Eucl 5) a' : Set (Eucl 5)) := by
          have h0 : ∀ᵐ x : Eucl 5 ∂volume, x ≠ 0 := by simp [ae_iff]
          filter_upwards [h0] with x hx0
          have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          change (x ∈ (fun x : Eucl 5 => ‖x‖) ⁻¹' Ioc a b ∩ ball5) =
            (x ∈ Metric.ball (0 : Eucl 5) 1 \ Metric.closedBall (0 : Eucl 5) a')
          refine propext ?_
          simp only [ball5, mem_inter_iff, mem_preimage, mem_Ioc, Metric.mem_ball,
            Metric.mem_closedBall, dist_zero_right, Set.mem_sdiff]
          rw [ha_eq, not_le, max_lt_iff]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h3, hxp, h1⟩,
            fun ⟨h3, _, h1⟩ => ⟨⟨h1, h3.le.trans h1b⟩, h3⟩⟩
        have hsub : Metric.closedBall (0 : Eucl 5) a' ⊆ Metric.ball (0 : Eucl 5) 1 :=
          Metric.closedBall_subset_ball (by rw [ha_eq]; exact max_lt zero_lt_one halt1)
        rw [measure_congr hset', measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
          (measure_closedBall_lt_top (x := (0 : Eucl 5)) (r := a')).ne,
          volume_ball5_radius 1 zero_le_one, volume_closedBall5_radius a' ha0, hbp,
          ← ENNReal.ofReal_sub _ (mul_nonneg volB_pos.le (by positivity)), mul_sub]
  have hrhs : ∫⁻ r in Ioc a b ∩ Ioo 0 1, ENNReal.ofReal (c5 * r ^ 4) =
      ENNReal.ofReal (volB * (b' ^ 5 - a' ^ 5)) := by
    have hb1 : b' ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hinter2 : (Ioc a b ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc a' b' := by
      have h1null : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
      refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null (fun r hr => ?_) h1null)
      simp only [mem_singleton_iff]
      by_contra hr1_ne
      simp only [mem_symmDiff, mem_inter_iff, mem_Ioc, mem_Ioo] at hr
      rcases hr with ⟨⟨⟨har, hrb⟩, hr0, hr1⟩, hn⟩ | ⟨⟨har, hrb⟩, hn⟩
      · exact hn ⟨max_lt hr0 ((min_le_right 1 a).trans_lt har),
          (le_min hr1.le hrb).trans (le_max_right 0 _)⟩
      · have hr0 : 0 < r := lt_of_le_of_lt ha0 har
        have hr1 : r < 1 := lt_of_le_of_ne (hrb.trans hb1) hr1_ne
        have hmina : min 1 a < r := lt_of_le_of_lt (le_max_right 0 _) har
        have har' : a < r := by
          rcases min_cases 1 a with ⟨_, h1a⟩ | ⟨h, _⟩
          · linarith
          · rwa [h] at hmina
        have hrb' : r ≤ b := by
          have hmb : r ≤ max 0 (min 1 b) := hrb
          rcases le_max_iff.mp hmb with h0 | hm
          · linarith
          · exact hm.trans (min_le_right 1 b)
        exact hn ⟨⟨har', hrb'⟩, hr0, hr1⟩
    rw [setLIntegral_congr hinter2]
    have hint : IntegrableOn (fun r : ℝ => c5 * r ^ 4) (Ioc a' b') volume :=
      ((continuous_const.mul (continuous_pow 4)).continuousOn).integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun r => mul_nonneg c5_pos.le (by positivity))),
      ← intervalIntegral.integral_of_le hab']
    have hftc : ∫ r in a'..b', c5 * r ^ 4 = volB * b' ^ 5 - volB * a' ^ 5 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => volB * s ^ 5)
        (f' := fun r : ℝ => c5 * r ^ 4) (fun r _ => ?_)
        ((continuous_const.mul (continuous_pow 4)).intervalIntegrable a' b')
      have hd : HasDerivAt (fun s : ℝ => volB * s ^ 5) (volB * (5 * r ^ 4)) r := by
        simpa using (hasDerivAt_pow 5 r).const_mul volB
      have heq : c5 * r ^ 4 = volB * (5 * r ^ 4) := by unfold c5; ring
      rwa [heq]
    rw [hftc, mul_sub]
  rw [hlhs, hrhs]

private theorem integral_radial (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ x in ball5, F ‖x‖ = c5 * ∫ r in Ioo (0 : ℝ) 1, F r * r ^ 4 := by
  have hm : AEMeasurable (fun x : Eucl 5 => ‖x‖) muB := continuous_norm.aemeasurable
  have h1 : ∫ x in ball5, F ‖x‖ =
      ∫ r, F r ∂(Measure.map (fun x : Eucl 5 => ‖x‖) muB) :=
    (integral_map hm hF.aestronglyMeasurable).symm
  rw [h1, map_norm_muB]
  have hd : AEMeasurable (fun r : ℝ => ENNReal.ofReal (c5 * r ^ 4))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((continuous_const.mul (continuous_pow 4)).measurable.ennreal_ofReal).aemeasurable
  have hlt : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (c5 * r ^ 4) < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd hlt]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, (ENNReal.ofReal (c5 * r ^ 4)).toReal • F r =
      ∫ r in Ioo (0 : ℝ) 1, c5 * (F r * r ^ 4) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun r _ => ?_)
    rw [ENNReal.toReal_ofReal (mul_nonneg c5_pos.le (by positivity)), smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul]

private noncomputable def sliceLine (i : Fin 5) (z : Fin 4 → ℝ) (t : ℝ) : Eucl 5 :=
  WithLp.toLp 2 (i.insertNth t z)

private theorem integral_eucl5_slice (i : Fin 5) {f : Eucl 5 → ℝ} (hf : Integrable f volume) :
    ∫ x : Eucl 5, f x = ∫ z : Fin 4 → ℝ, ∫ t : ℝ, f (sliceLine i z t) := by
  have hvp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).symm
  have hvp2 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) i).symm
  have h1 : ∫ x : Eucl 5, f x = ∫ p : Fin 5 → ℝ, f (WithLp.toLp 2 p) :=
    (hvp1.integral_comp' f).symm
  have hf1 : Integrable (fun p : Fin 5 → ℝ => f (WithLp.toLp 2 p)) volume :=
    (hvp1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  have h2 : ∫ p : Fin 5 → ℝ, f (WithLp.toLp 2 p) =
      ∫ q : ℝ × (Fin 4 → ℝ), f (sliceLine i q.2 q.1) :=
    (hvp2.integral_comp' (fun p : Fin 5 → ℝ => f (WithLp.toLp 2 p))).symm
  have hf2 : Integrable (fun q : ℝ × (Fin 4 → ℝ) => f (sliceLine i q.2 q.1)) volume :=
    (hvp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf1
  rw [h1, h2]
  exact MeasureTheory.integral_prod_symm _ hf2

private theorem hasDerivAt_sliceLine (i : Fin 5) (z : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (sliceLine i z) (EuclideanSpace.single i 1) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • (sliceLine i z (t + h) - sliceLine i z t) = EuclideanSpace.single i 1 := by
    intro h hh
    ext j
    by_cases hji : j = i
    · subst hji
      simp [sliceLine, hh]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
      simp [sliceLine, hne]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (heq h hh).symm

private theorem hasDerivAt_comp_sliceLine (i : Fin 5) {u : Eucl 5 → ℝ}
    (z : Fin 4 → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u (sliceLine i z t)) :
    HasDerivAt (fun s => u (sliceLine i z s)) (partialDeriv i u (sliceLine i z t)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sliceLine i z t)

private theorem contDiff_partialDeriv {N : ℕ} (i : Fin N) {u : Eucl N → ℝ} {k : ℕ∞}
    (hu : ContDiff ℝ (k + 1) u) : ContDiff ℝ k (partialDeriv i u) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hu.fderiv_right (m := k) (by exact le_rfl))

private theorem test_zero_of_not_mem {N : ℕ} {O : Set (Eucl N)} {φ : Eucl N → ℝ}
    (hφ : IsTestFunction O φ) {x : Eucl N} (hx : x ∉ O) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))

private theorem test_partialDeriv_zero_of_not_mem {N : ℕ} {O : Set (Eucl N)} (i : Fin N)
    {φ : Eucl N → ℝ} (hφ : IsTestFunction O φ) {x : Eucl N} (hx : x ∉ O) :
    partialDeriv i φ x = 0 := by
  have hev : φ =ᶠ[nhds x] 0 := by
    filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds (fun h => hx (hφ.2.2 h))]
      with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simp [partialDeriv, hev.fderiv_eq]

private theorem test_hasCompactSupport_partialDeriv {N : ℕ} {O : Set (Eucl N)}
    (i : Fin N) {φ : Eucl N → ℝ} (hφ : IsTestFunction O φ) :
    IsTestFunction O (partialDeriv i φ) := by
  refine ⟨contDiff_partialDeriv i (by simpa using hφ.1), ?_, ?_⟩
  · have hsub : tsupport (partialDeriv i φ) ⊆ tsupport φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra h0
      have hev : φ =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [partialDeriv, hev.fderiv_eq])
    exact HasCompactSupport.of_support_subset_isCompact hφ.2.1
      ((subset_tsupport _).trans hsub)
  · refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ) |>.trans hφ.2.2
    by_contra h0
    have hev : φ =ᶠ[nhds x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp [partialDeriv, hev.fderiv_eq])

private theorem test_memLp {N : ℕ} {O : Set (Eucl N)} {φ : Eucl N → ℝ}
    (hφ : IsTestFunction O φ) (p : ENNReal) : MemLp φ p (volume.restrict O) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict O

private theorem ibp_c1_test (i : Fin 5) {u φ : Eucl 5 → ℝ}
    (hu : ContDiff ℝ (1 : ℕ) u) (hφ : IsTestFunction ball5 φ) :
    ∫ x in ball5, u x * partialDeriv i φ x = - ∫ x in ball5, partialDeriv i u x * φ x := by
  have hdφ : IsTestFunction ball5 (partialDeriv i φ) := test_hasCompactSupport_partialDeriv i hφ
  have hcont1 : Continuous (fun x => u x * partialDeriv i φ x) :=
    hu.continuous.mul hdφ.1.continuous
  have hcont2 : Continuous (fun x => partialDeriv i u x * φ x) :=
    (contDiff_partialDeriv i (k := 0) (show ContDiff ℝ ((0 : ℕ∞) + 1) u from hu)).continuous.mul
      hφ.1.continuous
  have hcs1 : HasCompactSupport (fun x => u x * partialDeriv i φ x) := hdφ.2.1.mul_left
  have hcs2 : HasCompactSupport (fun x => partialDeriv i u x * φ x) := hφ.2.1.mul_left
  have hint : Integrable (fun x => u x * partialDeriv i φ x + partialDeriv i u x * φ x) volume :=
    (hcont1.integrable_of_hasCompactSupport hcs1).add
      (hcont2.integrable_of_hasCompactSupport hcs2)
  have hrestr1 : ∫ x in ball5, u x * partialDeriv i φ x = ∫ x, u x * partialDeriv i φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [test_zero_of_not_mem hdφ hx, mul_zero]
  have hrestr2 : ∫ x in ball5, partialDeriv i u x * φ x = ∫ x, partialDeriv i u x * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [test_zero_of_not_mem hφ hx, mul_zero]
  suffices hsum : ∫ x, (u x * partialDeriv i φ x + partialDeriv i u x * φ x) = 0 by
    rw [integral_add (hcont1.integrable_of_hasCompactSupport hcs1)
      (hcont2.integrable_of_hasCompactSupport hcs2)] at hsum
    linarith [hrestr1, hrestr2, hsum]
  rw [integral_eucl5_slice i hint]
  refine integral_eq_zero_of_ae (ae_of_all _ (fun z => ?_))
  let F : ℝ → ℝ := fun t => u (sliceLine i z t) * φ (sliceLine i z t)
  let F' : ℝ → ℝ := fun t =>
    u (sliceLine i z t) * partialDeriv i φ (sliceLine i z t) +
      partialDeriv i u (sliceLine i z t) * φ (sliceLine i z t)
  have hsupp : ∀ t : ℝ, 1 ≤ |t| → sliceLine i z t ∉ ball5 := by
    intro t ht hm
    have hlt : ‖sliceLine i z t‖ < 1 := by simpa [ball5] using hm
    have hcoord : |t| ≤ ‖sliceLine i z t‖ := by
      have hsq : ((sliceLine i z t) i) ^ 2 ≤ ‖sliceLine i z t‖ ^ 2 := by
        rw [norm_sq_eucl]
        exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simpa [sliceLine] using abs_le_of_sq_le_sq hsq (norm_nonneg _)
    linarith
  have hF'_out : ∀ t : ℝ, t ∉ Ioc (-2 : ℝ) 2 → F' t = 0 := by
    intro t ht
    have h1 : 1 ≤ |t| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnb := hsupp t h1
    simp [F', test_zero_of_not_mem hφ hnb, test_zero_of_not_mem hdφ hnb]
  have hred : ∫ t : ℝ, F' t = ∫ t in (-2 : ℝ)..2, F' t := by
    rw [show (∫ t in (-2 : ℝ)..2, F' t) = ∫ t in Ioc (-2 : ℝ) 2, F' t from
      intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hF'_out).symm
  change ∫ t : ℝ, F' t = 0
  rw [hred]
  have hcontF' : Continuous F' :=
    (hcont1.add hcont2).comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sliceLine i z t).continuousAt)
  have hftc : ∫ t in (-2 : ℝ)..2, F' t = F 2 - F (-2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_)
      (hcontF'.intervalIntegrable (-2) 2)
    have hdu := hasDerivAt_comp_sliceLine i z t
      (hu.differentiable (by norm_num) (sliceLine i z t))
    have hdφt := hasDerivAt_comp_sliceLine i z t
      ((hφ.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero _)
    have hmul : HasDerivAt F (F' t) t := by
      rw [show F' t = _ from add_comm _ _]; exact hdu.mul hdφt
    exact hmul
  rw [hftc]
  have hF2 : F 2 = 0 := by
    simp [F, test_zero_of_not_mem hφ (hsupp 2 (by norm_num))]
  have hFm2 : F (-2) = 0 := by
    simp [F, test_zero_of_not_mem hφ (hsupp (-2) (by norm_num))]
  rw [hF2, hFm2, sub_self]

private theorem norm_coord_le_eucl5 (x : Eucl 5) (i : Fin 5) : |x i| ≤ ‖x‖ := by
  have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eucl]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq hsq (norm_nonneg x)

private theorem sliceLine_continuous (i : Fin 5) (z : Fin 4 → ℝ) :
    Continuous (sliceLine i z) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sliceLine i z t).continuousAt

private theorem poincare_test {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    ∫ x in ball5, (u x) ^ 2 ≤ 4 * ∫ x in ball5, (partialDeriv 0 u x) ^ 2 := by
  have hdu : IsTestFunction ball5 (partialDeriv 0 u) := test_hasCompactSupport_partialDeriv 0 hu
  have hint_u : Integrable (fun x => (u x) ^ 2) volume :=
    (hu.1.continuous.pow 2).integrable_of_hasCompactSupport (hu.2.1.comp_left (zero_pow
      two_ne_zero))
  have hint_du : Integrable (fun x => (partialDeriv 0 u x) ^ 2) volume :=
    (hdu.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hdu.2.1.comp_left (zero_pow two_ne_zero))
  have hr1 : ∫ x in ball5, (u x) ^ 2 = ∫ x, (u x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [test_zero_of_not_mem hu hx])
  have hr2 : ∫ x in ball5, (partialDeriv 0 u x) ^ 2 = ∫ x, (partialDeriv 0 u x) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [test_zero_of_not_mem hdu hx])
  rw [hr1, hr2, integral_eucl5_slice 0 hint_u, integral_eucl5_slice 0 hint_du,
    ← integral_const_mul]
  have hf1 : Integrable (fun z : Fin 4 → ℝ => ∫ t : ℝ, (u (sliceLine 0 z t)) ^ 2) volume := by
    have hvp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).symm
    have hvp2 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0).symm
    have h := (hvp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      ((hvp1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_u)
    exact h.integral_prod_right
  have hf2 : Integrable
      (fun z : Fin 4 → ℝ => 4 * ∫ t : ℝ, (partialDeriv 0 u (sliceLine 0 z t)) ^ 2) volume := by
    have hvp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).symm
    have hvp2 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0).symm
    have h := (hvp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      ((hvp1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_du)
    exact h.integral_prod_right.const_mul 4
  refine integral_mono hf1 hf2 (fun z => ?_)
  let g : ℝ → ℝ := fun t => u (sliceLine 0 z t)
  let g' : ℝ → ℝ := fun t => partialDeriv 0 u (sliceLine 0 z t)
  have hg_cont : Continuous g := hu.1.continuous.comp (sliceLine_continuous 0 z)
  have hg'_cont : Continuous g' := hdu.1.continuous.comp (sliceLine_continuous 0 z)
  have hout : ∀ t : ℝ, 1 ≤ |t| → sliceLine 0 z t ∉ ball5 := by
    intro t ht hm
    have hlt : ‖sliceLine 0 z t‖ < 1 := by simpa [ball5] using hm
    have hc : |t| ≤ ‖sliceLine 0 z t‖ := by
      simpa [sliceLine] using norm_coord_le_eucl5 (sliceLine 0 z t) 0
    linarith
  have hI : ∫ t : ℝ, (g t) ^ 2 = ∫ t in Ioc (-1 : ℝ) 1, (g t) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      have h1 : 1 ≤ |t| := by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [g, test_zero_of_not_mem hu (hout t h1)]).symm
  let J : ℝ := ∫ s in Ioc (-1 : ℝ) 1, (g' s) ^ 2
  have hJ_le : J ≤ ∫ s : ℝ, (g' s) ^ 2 := by
    have hgi : Integrable (fun s => (g' s) ^ 2) volume :=
      (hg'_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
          fun s hs => by
            by_contra hnc
            have h1 : 1 ≤ |s| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hnc
              rcases hnc with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            exact hs (by simp [g', test_zero_of_not_mem hdu (hout s h1)]))
    exact setIntegral_le_integral hgi (ae_of_all _ fun _ => sq_nonneg _)
  have hpt : ∀ t ∈ Ioc (-1 : ℝ) 1, (g t) ^ 2 ≤ 2 * J := by
    intro t ⟨ht1, ht2⟩
    have hftc : ∫ s in (-1 : ℝ)..t, g' s = g t - g (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_comp_sliceLine 0 z s
          ((hu.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤
            (⊤ : ℕ∞))).differentiable one_ne_zero _))
        (hg'_cont.intervalIntegrable (-1) t)
    have hgm1 : g (-1) = 0 := test_zero_of_not_mem hu (hout (-1) (by norm_num))
    have hgt : g t = ∫ s in Ioc (-1 : ℝ) t, g' s := by
      rw [← intervalIntegral.integral_of_le ht1.le, hftc, hgm1, sub_zero]
    have hcs : (∫ s in Ioc (-1 : ℝ) t, g' s) ^ 2 ≤
        (t - (-1)) * ∫ s in Ioc (-1 : ℝ) t, (g' s) ^ 2 := by
      have hlen : 0 < t - (-1) := by linarith
      have hnn : 0 ≤ ∫ s in Ioc (-1 : ℝ) t, (g' s - (g t / (t + 1))) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)
      have hexp : ∀ s, (g' s - g t / (t + 1)) ^ 2 =
          (g' s) ^ 2 - (2 * (g t / (t + 1))) * g' s + (g t / (t + 1)) ^ 2 := fun s => by ring
      simp_rw [hexp] at hnn
      have hi1 : IntegrableOn (fun s => (g' s) ^ 2) (Ioc (-1) t) volume :=
        ((hg'_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun s => (2 * (g t / (t + 1))) * g' s) (Ioc (-1) t) volume :=
        ((hg'_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self).const_mul _
      have hi3 : IntegrableOn (fun _ : ℝ => (g t / (t + 1)) ^ 2) (Ioc (-1) t) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hvol_t : volume.real (Ioc (-1 : ℝ) t) = t - -1 := by
        rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hlen.le]
      have h12 : IntegrableOn (fun s => (g' s) ^ 2 - 2 * (g t / (t + 1)) * g' s)
          (Ioc (-1) t) volume := hi1.sub hi2
      rw [integral_add h12 hi3, integral_sub hi1 hi2, integral_const_mul,
        ← hgt, setIntegral_const, hvol_t, smul_eq_mul] at hnn
      have hmul := mul_nonneg hlen.le hnn
      have hne : t + 1 ≠ 0 := by linarith
      have hsimp : (t - -1) * ((∫ s in Ioc (-1) t, (g' s) ^ 2) -
          2 * (g t / (t + 1)) * g t + (t - -1) * (g t / (t + 1)) ^ 2) =
          (t - -1) * (∫ s in Ioc (-1) t, (g' s) ^ 2) - (g t) ^ 2 := by
        field_simp
        ring
      rw [hsimp] at hmul
      rw [← hgt]
      linarith
    have hsub : ∫ s in Ioc (-1 : ℝ) t, (g' s) ^ 2 ≤ J :=
      setIntegral_mono_set
        (((hg'_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans ht2⟩)
    have hJnn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)
    rw [hgt]
    calc (∫ s in Ioc (-1 : ℝ) t, g' s) ^ 2
        ≤ (t - -1) * ∫ s in Ioc (-1 : ℝ) t, (g' s) ^ 2 := hcs
      _ ≤ (t - -1) * J := mul_le_mul_of_nonneg_left hsub (by linarith)
      _ ≤ 2 * J := mul_le_mul_of_nonneg_right (by linarith) hJnn
  calc ∫ t : ℝ, (g t) ^ 2
      = ∫ t in Ioc (-1 : ℝ) 1, (g t) ^ 2 := hI
    _ ≤ ∫ _ in Ioc (-1 : ℝ) 1, (2 * J) :=
        setIntegral_mono_on
          (((hg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hpt
    _ = 4 * J := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Ioc (-1 : ℝ) 1) = 2 := by
          rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        rw [hvol]; ring
    _ ≤ 4 * ∫ s : ℝ, (g' s) ^ 2 := mul_le_mul_of_nonneg_left hJ_le (by norm_num)

private theorem integral_interval_sq_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ s in Ioc (0 : ℝ) 1, f s) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (f s) ^ 2 := by
  let m : ℝ := ∫ s in Ioc (0 : ℝ) 1, f s
  have hnn : 0 ≤ ∫ s in Ioc (0 : ℝ) 1, (f s - m) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)
  have hi1 : IntegrableOn (fun s => (f s) ^ 2) (Ioc 0 1) volume :=
    ((hf.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun s => (2 * m) * f s) (Ioc 0 1) volume :=
    ((hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
  have hi3 : IntegrableOn (fun _ : ℝ => m ^ 2) (Ioc 0 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hexp : ∀ s, (f s - m) ^ 2 = (f s) ^ 2 - (2 * m) * f s + m ^ 2 := fun _ => by ring
  simp_rw [hexp] at hnn
  have hvol01 : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have h12 : IntegrableOn (fun s => (f s) ^ 2 - 2 * m * f s) (Ioc 0 1) volume := hi1.sub hi2
  rw [integral_add h12 hi3, integral_sub hi1 hi2, integral_const_mul,
    setIntegral_const, hvol01, one_smul] at hnn
  change 0 ≤ (∫ s in Ioc (0 : ℝ) 1, (f s) ^ 2) - 2 * m * m + m ^ 2 at hnn
  linarith

private theorem fderiv_apply_eucl5 {u : Eucl 5 → ℝ} {x h : Eucl 5} :
    fderiv ℝ u x h = ∑ i : Fin 5, h i * partialDeriv i u x := by
  have hdecomp : h = ∑ i : Fin 5, h i • EuclideanSpace.single i 1 := by
    ext j
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero]
    simp
  conv_lhs => rw [hdecomp]
  simp [map_sum, map_smul, partialDeriv, smul_eq_mul]

private theorem translate_sq_test {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) (h : Eucl 5) :
    ∫ x : Eucl 5, (u (x + h) - u x) ^ 2 ≤
      ‖h‖ ^ 2 * ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i u x) ^ 2 := by
  have hdu : ∀ i : Fin 5, IsTestFunction ball5 (partialDeriv i u) :=
    fun i => test_hasCompactSupport_partialDeriv i hu
  have hpt : ∀ x : Eucl 5, (u (x + h) - u x) ^ 2 ≤
      ‖h‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ∑ i : Fin 5, (partialDeriv i u (x + s • h)) ^ 2 := by
    intro x
    let g : ℝ → ℝ := fun s => ∑ i : Fin 5, h i * partialDeriv i u (x + s • h)
    have hgc : Continuous g :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        ((hdu i).1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hftc : ∫ s in (0 : ℝ)..1, g s = u (x + h) - u x := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => u (x + t • h)) (g s) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ => x + t • h) h s := by
          simpa using ((hasDerivAt_id s).smul_const h).const_add x
        have h2 := ((hu.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero (x + s • h)).hasFDerivAt.comp_hasDerivAt s h1
        rw [fderiv_apply_eucl5] at h2; exact h2
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => u (x + t • h)) hd
        (hgc.intervalIntegrable 0 1)).trans (by simp)
    have hsq : (u (x + h) - u x) ^ 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (g s) ^ 2 := by
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
      exact integral_interval_sq_le hgc.continuousOn
    have hcs : ∀ s : ℝ, (g s) ^ 2 ≤
        ‖h‖ ^ 2 * ∑ i : Fin 5, (partialDeriv i u (x + s • h)) ^ 2 := by
      intro s
      rw [norm_sq_eucl]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h
        (fun i => partialDeriv i u (x + s • h))
    refine hsq.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono (hgc.continuousOn.pow 2 |>.integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self) ?_ hcs
    exact ((continuous_finsetSum _ fun i _ => ((hdu i).1.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).pow 2).const_mul (‖h‖ ^ 2)
      |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcs_lhs : HasCompactSupport (fun x : Eucl 5 => (u (x + h) - u x) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Eucl 5) (1 + ‖h‖)) (fun x hx => ?_)
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hn1 : x ∉ ball5 := fun hm => hgt <| by
      have : ‖x‖ < 1 := by simpa [ball5] using hm
      linarith [norm_nonneg h]
    have hn2 : x + h ∉ ball5 := fun hm => hgt <| by
      have : ‖x + h‖ < 1 := by simpa [ball5] using hm
      have htr := norm_sub_le (x + h) h
      rw [add_sub_cancel_right] at htr
      linarith
    exact hx (by simp [test_zero_of_not_mem hu hn1, test_zero_of_not_mem hu hn2])
  have hint_lhs : Integrable (fun x : Eucl 5 => (u (x + h) - u x) ^ 2) volume :=
    (((hu.1.continuous.comp (continuous_id.add continuous_const)).sub hu.1.continuous).pow 2)
      |>.integrable_of_hasCompactSupport hcs_lhs
  let Φ : Eucl 5 × ℝ → ℝ := fun p => ∑ i : Fin 5, (partialDeriv i u (p.1 + p.2 • h)) ^ 2
  have hΦ_int : Integrable Φ (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont : Continuous Φ := continuous_finsetSum _ fun i _ =>
      ((hdu i).1.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).pow 2
    obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, tsupport (partialDeriv i u) ⊆
        Metric.closedBall (0 : Eucl 5) R :=
      ⟨1, zero_le_one, fun i => ((hdu i).2.2).trans Metric.ball_subset_closedBall⟩
    let B : Set (Eucl 5) := Metric.closedBall 0 (R + ‖h‖)
    have hsupp : ∀ x : Eucl 5, ∀ s ∈ Ioc (0 : ℝ) 1, x ∉ B → Φ (x, s) = 0 := by
      intro x s ⟨hs0, hs1⟩ hxB
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnotin : x + s • h ∉ tsupport (partialDeriv i u) := by
        intro hm
        have h1 : ‖x + s • h‖ ≤ R := by simpa using hR.2 i hm
        have h2 : ‖s • h‖ ≤ ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          exact mul_le_of_le_one_left (norm_nonneg h) hs1
        have h3 : ‖x‖ ≤ R + ‖h‖ := by
          have := norm_sub_le (x + s • h) (s • h)
          rw [add_sub_cancel_right] at this
          linarith
        exact hxB (by simpa [B] using h3)
      simp [image_eq_zero_of_notMem_tsupport hnotin]
    have hbd : IntegrableOn Φ (B ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _ |>.prod isCompact_Icc)
    have hconv : Integrable ((B ×ˢ (univ : Set ℝ)).indicator Φ)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [integrable_indicator_iff (measurableSet_closedBall.prod MeasurableSet.univ)]
      have hpr : (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))).restrict (B ×ˢ univ) =
          (volume.prod volume).restrict (B ×ˢ Ioc (0 : ℝ) 1) := by
        have h1 := (Measure.prod_restrict (μ := (volume : Measure (Eucl 5)))
          (ν := (volume : Measure ℝ)) (univ : Set (Eucl 5)) (Ioc (0 : ℝ) 1)).symm
        rw [Measure.restrict_univ] at h1
        rw [← h1, Measure.restrict_restrict (measurableSet_closedBall.prod MeasurableSet.univ)]
        congr 1; ext ⟨y, r⟩; simp [B]
      change Integrable Φ ((volume.prod (volume.restrict (Ioc (0 : ℝ) 1))).restrict (B ×ˢ univ))
      rw [hpr]
      exact hbd.mono_set (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    refine hconv.congr ?_
    have hae : ∀ᵐ p : Eucl 5 × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))),
        p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with ⟨x, s⟩ hs
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hsupp x s hs hx]
  calc ∫ x : Eucl 5, (u (x + h) - u x) ^ 2
      ≤ ∫ x : Eucl 5, ‖h‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, Φ (x, s) :=
        integral_mono hint_lhs (hΦ_int.integral_prod_left.const_mul _) hpt
    _ = ‖h‖ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ∫ x : Eucl 5, Φ (x, s) := by
        rw [integral_const_mul, integral_integral_swap hΦ_int]
    _ = ‖h‖ ^ 2 * ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i u x) ^ 2 := by
        congr 1
        have hconst : ∀ s : ℝ, ∫ x : Eucl 5, Φ (x, s) =
            ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i u x) ^ 2 := by
          intro s
          have hi : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
              Integrable (fun x : Eucl 5 => (partialDeriv i u (x + s • h)) ^ 2) volume := by
            intro i _
            have h0 : Integrable (fun x : Eucl 5 => (partialDeriv i u x) ^ 2) volume :=
              ((hdu i).1.continuous.pow 2).integrable_of_hasCompactSupport
                ((hdu i).2.1.comp_left (zero_pow two_ne_zero))
            exact h0.comp_add_right (s • h)
          rw [integral_finsetSum _ hi]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add_right_eq_self (fun x : Eucl 5 => (partialDeriv i u x) ^ 2) (s • h)]
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            simp [test_zero_of_not_mem (hdu i) hx]
        simp_rw [hconst]
        rw [setIntegral_const]
        have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
          rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
        rw [hvol, one_smul]

private theorem smooth_approx_compactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) (hsub : tsupport g ⊆ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x : E, |φ x - g x| ≤ η := by
  obtain ⟨δ₁, hδ₁, hth⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ Metric.thickening δ₁ (tsupport g) ⊆ U :=
    hgs.exists_thickening_subset_open hU hsub
  obtain ⟨δ₂, hδ₂, huc⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) η hη
  let ε : ℝ := min (δ₁ / 2) δ₂
  have hε : 0 < ε := lt_min (half_pos hδ₁) hδ₂
  obtain ⟨φ, hφc, hφd⟩ := hgc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hε
  have hzero : ∀ a : E, a ∉ Metric.cthickening (δ₁ / 2) (tsupport g) → φ a = 0 := by
    intro a ha
    have hga : g a = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => ha (Metric.self_subset_cthickening _ hm))
    have hball : ∀ x ∈ Metric.ball a ε, dist (g x) (g a) ≤ 0 := by
      intro x hx
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => ha <|
        Metric.mem_cthickening_of_dist_le a x (δ₁ / 2) (tsupport g) hm
          ((dist_comm a x ▸ (Metric.mem_ball.mp hx).le).trans (min_le_left _ _))
      simp [hgx, hga]
    have hd0 := hφd a 0 hball
    simpa [hga, Real.dist_eq] using hd0
  have hts : tsupport φ ⊆ Metric.cthickening (δ₁ / 2) (tsupport g) := by
    rw [tsupport]
    refine closure_minimal (fun a ha => ?_) Metric.isClosed_cthickening
    by_contra hna
    exact ha (hzero a hna)
  have hct_sub : Metric.cthickening (δ₁ / 2) (tsupport g) ⊆
      Metric.thickening δ₁ (tsupport g) :=
    Metric.cthickening_subset_thickening' hδ₁ (half_lt_self hδ₁) (tsupport g)
  have hcs : HasCompactSupport φ := by
    obtain ⟨R, hR⟩ := hgs.isBounded.subset_closedBall (0 : E)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (R + δ₁)) ((subset_tsupport φ).trans (hts.trans ?_))
    refine hct_sub.trans (fun x hx => ?_)
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hyR : ‖y‖ ≤ R := by simpa using hR hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr := dist_triangle x y 0
    rw [dist_zero_right, dist_zero_right] at htr
    linarith
  refine ⟨φ, hφc, hcs, hts.trans (hct_sub.trans hth), fun a => ?_⟩
  simpa [Real.dist_eq] using hφd a η (fun x hx =>
    (huc (lt_of_lt_of_le hx (min_le_right _ _))).le)

private theorem orthog_zero_of_dense_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) (hfin : μ U < ⊤)
    (Kseq : ℕ → Set E) (hKc : ∀ n, IsCompact (Kseq n)) (hKs : ∀ n, Kseq n ⊆ U)
    (hKu : (⋃ n, Kseq n) = U) (f : Lp ℝ 2 (μ.restrict U))
    (horth : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, (f : E → ℝ) x * φ x ∂μ = 0) : f = 0 := by
  have hinner_zero : ∀ K : Set E, IsCompact K → K ⊆ U →
      ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ = 0 := by
    intro K hK hKU
    by_contra hne
    have hnn : 0 ≤ ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ :=
      setIntegral_nonneg hK.measurableSet fun _ _ => sq_nonneg _
    have hpos : 0 < ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ := lt_of_le_of_ne hnn (Ne.symm hne)
    let ε : ℝ := (∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ) / (2 * (‖f‖ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hU hKU
    let W : Set E := Metric.thickening (δ / 2) K
    have hW_open : IsOpen W := Metric.isOpen_thickening
    have hKW : K ⊆ W := Metric.self_subset_thickening (half_pos hδ) K
    have hW_cl : closure W ⊆ U :=
      (Metric.closure_thickening_subset_cthickening (δ / 2) K).trans
        ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hth)
    have hW_cpct : IsCompact (closure W) := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) (R +
        δ)) isClosed_closure ?_
      refine (Metric.closure_thickening_subset_cthickening (δ / 2) K).trans
        ((Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans fun x hx => ?_)
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
      have hyR : ‖y‖ ≤ R := by simpa using hR hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have htr := dist_triangle x y 0
      rw [dist_zero_right, dist_zero_right] at htr
      linarith
    obtain ⟨χ, hχ0, hχ1, hχc⟩ :
        ∃ χ : E → ℝ, (∀ x ∈ K, χ x = 1) ∧ (∀ x ∈ Wᶜ, χ x = 0) ∧
          Continuous χ ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨c, hc0, hc1, hcb⟩ := exists_continuous_zero_one_of_isClosed
        hW_open.isClosed_compl hK.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKW)
      exact ⟨c, hc1, hc0, c.continuous, hcb⟩
    have hfK : MemLp (K.indicator (f : E → ℝ)) 2 μ := by
      refine (memLp_indicator_iff_restrict hK.measurableSet).mpr ?_
      exact (Lp.memLp f).mono_measure (Measure.restrict_mono hKU le_rfl)
    obtain ⟨g0, _, hg0d, hg0c, _⟩ := hfK.exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ENNReal) ≠ ⊤) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    let g : E → ℝ := fun x => χ x * g0 x
    have hgc : Continuous g := hχc.1.mul hg0c
    have hgsub : tsupport g ⊆ closure W :=
      closure_minimal (fun x hx => subset_closure <| by
        by_contra hxW
        exact hx (by simp [g, hχ1 x hxW])) isClosed_closure
    have hgs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hW_cpct ((subset_tsupport g).trans hgsub)
    have hgd : eLpNorm (fun x => K.indicator (f : E → ℝ) x - g x) 2 μ ≤
        ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_mono fun x => ?_).trans hg0d
      by_cases hxK : x ∈ K
      · simp [g, hxK, hχ0 x hxK]
      · simp only [g, Pi.sub_apply, indicator_of_notMem hxK, zero_sub, Real.norm_eq_abs,
          abs_neg, abs_mul]
        rw [abs_of_nonneg (hχc.2 x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχc.2 x).2
    let M : ℝ := Real.sqrt ((μ U).toReal) + 1
    obtain ⟨φ, hφc, hφs, hφsub, hφd⟩ :=
      smooth_approx_compactSupport hU hgc hgs (hgsub.trans hW_cl)
        (show 0 < ε / (2 * M) by positivity)
    have hφm : MemLp φ 2 (μ.restrict U) :=
      (hφc.continuous.memLp_of_hasCompactSupport hφs).restrict U
    have hgm : MemLp g 2 (μ.restrict U) :=
      (hgc.memLp_of_hasCompactSupport hgs).restrict U
    have hfKm : MemLp (K.indicator (f : E → ℝ)) 2 (μ.restrict U) :=
      hfK.restrict U
    have hd1 : eLpNorm (fun x => K.indicator (f : E → ℝ) x - g x) 2 (μ.restrict U) ≤
        ENNReal.ofReal (ε / 2) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgd
    have hd2 : eLpNorm (fun x => g x - φ x) 2 (μ.restrict U) ≤
        ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_ae_bound (C := ε / (2 * M)) (ae_of_all _ fun x => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_sub_comm]; exact hφd x
      · have hmu : μ.restrict U univ = ENNReal.ofReal ((μ U).toReal) := by
          simp [ENNReal.ofReal_toReal hfin.ne]
        have hrp : ENNReal.ofReal ((μ U).toReal) ^ ((2 : ENNReal).toReal)⁻¹ =
            ENNReal.ofReal (Real.sqrt ((μ U).toReal)) := by
          rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
        rw [hmu, hrp, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : Real.sqrt ((μ U).toReal) ≤ M := by simp [M]
        calc Real.sqrt ((μ U).toReal) * (ε / (2 * M))
            ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ε / 2 := by
              have hM : M ≠ 0 := by positivity
              field_simp
    have htot : eLpNorm (fun x => K.indicator (f : E → ℝ) x - φ x) 2 (μ.restrict U) ≤
        ENNReal.ofReal ε := by
      have heq : (fun x => K.indicator (f : E → ℝ) x - φ x) =
          fun x => (K.indicator (f : E → ℝ) x - g x) + (g x - φ x) := by ext x; ring
      rw [heq]
      refine (eLpNorm_add_le (hfKm.aestronglyMeasurable.sub hgm.aestronglyMeasurable)
        (hgm.aestronglyMeasurable.sub hφm.aestronglyMeasurable) one_le_two).trans ?_
      refine (add_le_add hd1 hd2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let diffLp : Lp ℝ 2 (μ.restrict U) := (hfKm.sub hφm).toLp _
    have hnorm : ‖diffLp‖ ≤ ε := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hfKm.sub hφm).coeFn_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans
        (by rw [ENNReal.toReal_ofReal hε.le])
    have hinn_eq : @inner ℝ (Lp ℝ 2 (μ.restrict U)) _ f diffLp =
        ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ := by
      rw [L2.inner_def]
      have hc : ∫ x, inner ℝ ((f : E → ℝ) x) ((diffLp : E → ℝ) x) ∂(μ.restrict U) =
          ∫ x in U, ((f : E → ℝ) x * K.indicator (f : E → ℝ) x -
            (f : E → ℝ) x * φ x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hfKm.sub hφm).coeFn_toLp] with x hx
        change (diffLp : E → ℝ) x = K.indicator (f : E → ℝ) x - φ x at hx
        rw [hx]
        change (K.indicator (f : E → ℝ) x - φ x) * (f : E → ℝ) x = _
        ring
      have hi_a : Integrable (fun x => (f : E → ℝ) x * K.indicator (f : E → ℝ) x)
          (μ.restrict U) := (Lp.memLp f).integrable_mul hfKm
      have hi_b : Integrable (fun x => (f : E → ℝ) x * φ x) (μ.restrict U) :=
        (Lp.memLp f).integrable_mul hφm
      rw [hc, integral_sub hi_a hi_b,
        horth φ hφc hφs hφsub, sub_zero]
      have hind : (fun x => (f : E → ℝ) x * K.indicator (f : E → ℝ) x) =
          K.indicator (fun x => ((f : E → ℝ) x) ^ 2) := by
        ext x; by_cases hx : x ∈ K <;> simp [hx, sq]
      have h1 := integral_indicator (μ := μ.restrict U) hK.measurableSet
        (f := fun x => ((f : E → ℝ) x) ^ 2)
      rw [Measure.restrict_restrict hK.measurableSet, inter_eq_self_of_subset_left hKU] at h1
      rw [hind, h1]
    have hcs := real_inner_le_norm f diffLp
    rw [hinn_eq] at hcs
    have hle : ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ ≤ (∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ) / 2 := calc
      ∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ ≤ ‖f‖ * ‖diffLp‖ := hcs
      _ ≤ ‖f‖ * ε := mul_le_mul_of_nonneg_left hnorm (norm_nonneg f)
      _ ≤ (‖f‖ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = (∫ x in K, ((f : E → ℝ) x) ^ 2 ∂μ) / 2 := by
          have : ‖f‖ + 1 ≠ 0 := by positivity
          simp only [ε]; field_simp
    linarith
  rw [← norm_eq_zero]
  by_contra hne
  have hsq_pos : 0 < ∫ x in U, ((f : E → ℝ) x) ^ 2 ∂μ := by
    have hpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hne))
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hpos
    convert hpos using 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [sq]
  have hzero_ae : ∀ᵐ x ∂(μ.restrict U), ((f : E → ℝ) x) ^ 2 = 0 := by
    have hae_each : ∀ n, ∀ᵐ x ∂(μ.restrict (Kseq n)), ((f : E → ℝ) x) ^ 2 = 0 := fun n =>
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((Lp.memLp f).integrable_sq.mono_measure
          (Measure.restrict_mono (hKs n) le_rfl))).mp (hinner_zero (Kseq n) (hKc n) (hKs n))
    have hunion : μ.restrict U {x | ((f : E → ℝ) x) ^ 2 ≠ 0} = 0 := by
      have hsub : {x | ((f : E → ℝ) x) ^ 2 ≠ 0} ∩ U ⊆
          ⋃ n, {x | ((f : E → ℝ) x) ^ 2 ≠ 0} ∩ Kseq n := by
        intro x ⟨hx1, hxU⟩
        rw [← hKu, mem_iUnion] at hxU
        obtain ⟨n, hn⟩ := hxU
        exact mem_iUnion.mpr ⟨n, hx1, hn⟩
      rw [Measure.restrict_apply' hU.measurableSet]
      refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
      have h0 := ae_iff.mp (hae_each n)
      rwa [Measure.restrict_apply' (hKc n).measurableSet] at h0
    simpa [ae_iff] using hunion
  rw [integral_congr_ae hzero_ae, integral_zero] at hsq_pos
  exact lt_irrefl 0 hsq_pos

private theorem finite_rank_isCompact {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ι : Type*} (s : Finset ι) (ℓ : ι → H →L[ℝ] ℝ) (v : ι → H) :
    IsCompactOperator ((∑ i ∈ s, (ℓ i).smulRight (v i) : H →L[ℝ] H)) := by
  classical
  refine Finset.induction_on s ?_ (fun a t hat ih => ?_)
  · simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℝ] H))
  · rw [Finset.sum_insert hat]
    have h2 : IsCompactOperator ((ℓ a).smulRight (v a)) := by
      refine (isCompactOperator_iff_isCompact_closure_image_closedBall
        ((ℓ a).smulRight (v a)).toLinearMap one_pos).mpr ?_
      let K : Set H := (fun r : ℝ => r • v a) '' Icc (-‖ℓ a‖) ‖ℓ a‖
      have hK : IsCompact K := isCompact_Icc.image (continuous_id.smul continuous_const)
      refine IsCompact.of_isClosed_subset hK isClosed_closure (closure_minimal ?_ hK.isClosed)
      rintro _ ⟨x, hx, rfl⟩
      have hnx : ‖x‖ ≤ 1 := by simpa using hx
      have hle : |ℓ a x| ≤ ‖ℓ a‖ := by
        simpa [Real.norm_eq_abs] using (ℓ a).le_opNorm_of_le hnx
      exact ⟨ℓ a x, abs_le.mp hle, rfl⟩
    exact h2.add ih

private theorem compact_symm_finite_eigvals_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) :
    {ν : ℝ | c ≤ ν ∧ Module.End.HasEigenvalue T.toLinearMap ν}.Finite := by
  by_contra hinf
  let S := {ν : ℝ | c ≤ ν ∧ Module.End.HasEigenvalue T.toLinearMap ν}
  let emb : ℕ ↪ S := Set.Infinite.natEmbedding S hinf
  have hex : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧ T u = (emb n).1 • u := by
    intro n
    obtain ⟨v, hv1, hv2⟩ := (emb n).2.2.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hv1
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv2
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn], ?_⟩
    rw [map_smul, show T v = (emb n).1 • v from hv1, smul_comm]
  choose u hu_norm hu_eig using hex
  have horth : ∀ m n : ℕ, m ≠ n → @inner ℝ H _ (u m) (u n) = 0 := by
    intro m n hmn
    have hne : (emb m).1 ≠ (emb n).1 := fun h => hmn (emb.injective (Subtype.ext h))
    have hm : u m ∈ Module.End.eigenspace T.toLinearMap (emb m).1 := by
      rw [Module.End.mem_eigenspace_iff]; exact hu_eig m
    have hn : u n ∈ Module.End.eigenspace T.toLinearMap (emb n).1 := by
      rw [Module.End.mem_eigenspace_iff]; exact hu_eig n
    exact hsym.orthogonalFamily_eigenspaces hne ⟨u m, hm⟩ ⟨u n, hn⟩
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    hcomp.isCompact_closure_image_closedBall (1 : ℝ)
  have hmem : ∀ n : ℕ, T (u n) ∈ closure (T '' Metric.closedBall (0 : H) 1) := fun n =>
    subset_closure ⟨u n, by simp [Metric.mem_closedBall, dist_zero_right, hu_norm n], rfl⟩
  obtain ⟨z, _, φ, hφm, hφt⟩ := hK.isSeqCompact hmem
  have hcauchy := hφt.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy c hc
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  change dist (T (u (φ N))) (T (u (φ (N + 1)))) < c at hlt
  rw [dist_eq_norm] at hlt
  have hne : φ N ≠ φ (N + 1) := (hφm (Nat.lt_succ_self N)).ne
  have hdiff : ‖T (u (φ N)) - T (u (φ (N + 1)))‖ ^ 2 ≥ 2 * c ^ 2 := by
    rw [norm_sub_sq_real, hu_eig (φ N), hu_eig (φ (N + 1)),
      inner_smul_left, inner_smul_right, horth _ _ hne,
      norm_smul, norm_smul, hu_norm, hu_norm]
    have hc1 : c ≤ (emb (φ N)).1 := (emb (φ N)).2.1
    have hc2 : c ≤ (emb (φ (N + 1))).1 := (emb (φ (N + 1))).2.1
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, sq_abs]
    nlinarith
  nlinarith [norm_nonneg (T (u (φ N)) - T (u (φ (N + 1)))), sq_pos_of_pos hc]

private theorem compact_pos_infinite_eigvals {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (T : H →L[ℝ] H) (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ x : H, x ≠ 0 → 0 < @inner ℝ H _ x (T x)) :
    {ν : ℝ | Module.End.HasEigenvalue T.toLinearMap ν}.Infinite := by
  have heig_pos : ∀ ν : ℝ, Module.End.HasEigenvalue T.toLinearMap ν → 0 < ν := by
    intro ν hν
    obtain ⟨v, hv1, hv2⟩ := hν.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hv1
    have hp := hpos v hv2
    change 0 < @inner ℝ H _ v (T.toLinearMap v) at hp
    rw [hv1, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg ‖v‖)
  by_contra hfin_not
  have hfin : {ν : ℝ | Module.End.HasEigenvalue T.toLinearMap ν}.Finite :=
    Set.not_infinite.mp hfin_not
  let F : Finset ℝ := hfin.toFinset
  let W : Submodule ℝ H := ⨆ ν ∈ F, Module.End.eigenspace T.toLinearMap ν
  have hW_eq : (⨆ ν : ℝ, Module.End.eigenspace T.toLinearMap ν) = W := by
    refine le_antisymm (iSup_le fun ν => ?_) (iSup₂_le fun ν _ => le_iSup _ ν)
    by_cases hν : Module.End.HasEigenvalue T.toLinearMap ν
    · exact le_iSup₂_of_le ν (hfin.mem_toFinset.mpr hν) le_rfl
    · have hbot : Module.End.eigenspace T.toLinearMap ν = ⊥ := by
        by_contra hnb
        exact hν (Module.End.hasEigenvalue_iff.mpr hnb)
      rw [hbot]; exact bot_le
  have hW_fd : FiniteDimensional ℝ W := by
    have hfd_each : ∀ ν : F, FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap ν.1) := by
      intro ν
      have hν : Module.End.HasEigenvalue T.toLinearMap ν.1 := hfin.mem_toFinset.mp ν.2
      exact T.finite_dimensional_eigenspace hcomp ν.1 (heig_pos ν.1 hν).ne'
    have hW2 : W = ⨆ ν : F, Module.End.eigenspace T.toLinearMap ν.1 := by
      simp [W, iSup_subtype]
    rw [hW2]
    exact Submodule.finiteDimensional_iSup (fun ν : F => Module.End.eigenspace T.toLinearMap ν.1)
  have hW_orth : Wᗮ = ⊥ := by
    rw [← hW_eq]
    exact T.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym
  have hW_closed : IsClosed (W : Set H) := W.closed_of_finiteDimensional
  have hW_top : W = ⊤ := by
    have h1 := Submodule.orthogonal_orthogonal (K := W)
    have _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    rw [hW_orth, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  refine hinf ?_
  exact Module.Finite.equiv ((LinearEquiv.ofEq W ⊤ hW_top).trans Submodule.topEquiv)

private theorem max_of_eigvals_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (heig_pos : ∀ ν : ℝ, Module.End.HasEigenvalue T.toLinearMap ν → 0 < ν)
    {A : Set ℝ} (hA : A ⊆ {ν : ℝ | Module.End.HasEigenvalue T.toLinearMap ν})
    (hne : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, x ≤ m := by
  obtain ⟨a, ha⟩ := hne
  have hap : 0 < a := heig_pos a (hA ha)
  have hfin : (A ∩ Ici a).Finite :=
    (compact_symm_finite_eigvals_ge T hcomp hsym hap).subset fun x ⟨hxA, hxa⟩ => ⟨hxa, hA hxA⟩
  have hfn : hfin.toFinset.Nonempty := ⟨a, hfin.mem_toFinset.mpr ⟨ha, mem_Ici.mpr le_rfl⟩⟩
  refine ⟨hfin.toFinset.max' hfn, (hfin.mem_toFinset.mp (Finset.max'_mem _ hfn)).1, fun x hx => ?_⟩
  by_cases hxa : a ≤ x
  · exact Finset.le_max' _ x (hfin.mem_toFinset.mpr ⟨hx, hxa⟩)
  · exact (le_of_not_ge hxa).trans
      (Finset.le_max' _ a (hfin.mem_toFinset.mpr ⟨ha, mem_Ici.mpr le_rfl⟩))

private theorem compact_pos_strictAnti_eigvals {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (T : H →L[ℝ] H) (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ x : H, x ≠ 0 → 0 < @inner ℝ H _ x (T x)) :
    ∃ σ : ℕ → ℝ,
      (∀ m, 0 < σ m) ∧
      StrictAnti σ ∧
      (∀ m, Module.End.HasEigenvalue T.toLinearMap (σ m)) ∧
      (∀ ν, Module.End.HasEigenvalue T.toLinearMap ν → ∃ m, ν = σ m) ∧
      Tendsto σ atTop (nhds 0) := by
  let S : Set ℝ := {ν : ℝ | Module.End.HasEigenvalue T.toLinearMap ν}
  have heig_pos : ∀ ν ∈ S, 0 < ν := by
    intro ν hν
    obtain ⟨v, hv1, hv2⟩ := hν.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hv1
    have hp := hpos v hv2
    change 0 < @inner ℝ H _ v (T.toLinearMap v) at hp
    rw [hv1, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg ‖v‖)
  have hS_inf : S.Infinite := compact_pos_infinite_eigvals hinf T hcomp hsym hpos
  have hstep : ∀ t : ℝ, 0 < t → ∃ m ∈ S ∩ Iio t, ∀ x ∈ S ∩ Iio t, x ≤ m := by
    intro t ht
    have hfin := compact_symm_finite_eigvals_ge T hcomp hsym ht
    have hne : (S \ {ν ∈ S | t ≤ ν}).Nonempty := (hS_inf.sdiff (hfin.subset fun x hx =>
      ⟨hx.2, hx.1⟩)).nonempty
    have hne' : (S ∩ Iio t).Nonempty := by
      obtain ⟨x, hxS, hxn⟩ := hne
      exact ⟨x, hxS, lt_of_not_ge fun hge => hxn ⟨hxS, hge⟩⟩
    exact max_of_eigvals_subset T hcomp hsym heig_pos inter_subset_left hne'
  obtain ⟨s0, hs0S, hs0max⟩ := max_of_eigvals_subset T hcomp hsym heig_pos Subset.rfl
    hS_inf.nonempty
  have hnext : ∀ x : {r : ℝ // 0 < r},
      {r : ℝ // 0 < r ∧ r ∈ S ∧ r < x.1 ∧ ∀ y ∈ S, y < x.1 → y ≤ r} := fun x =>
    let h := hstep x.1 x.2
    ⟨Classical.choose h,
      heig_pos _ (Classical.choose_spec h).1.1,
      (Classical.choose_spec h).1.1,
      (Classical.choose_spec h).1.2,
      fun y hyS hylt => (Classical.choose_spec h).2 y ⟨hyS, hylt⟩⟩
  let seq : ℕ → {r : ℝ // 0 < r} := fun m =>
    Nat.rec ⟨s0, heig_pos s0 hs0S⟩ (fun _ prev => ⟨(hnext prev).1, (hnext prev).2.1⟩) m
  let σ : ℕ → ℝ := fun m => (seq m).1
  have hσ_pos : ∀ m, 0 < σ m := fun m => (seq m).2
  have hσ_mem : ∀ m, σ m ∈ S := by
    intro m; cases m with
    | zero => exact hs0S
    | succ k => exact (hnext (seq k)).2.2.1
  have hσ_succ : ∀ k, σ (k + 1) < σ k := fun k => (hnext (seq k)).2.2.2.1
  have hσ_max : ∀ k y, y ∈ S → y < σ k → y ≤ σ (k + 1) :=
    fun k y hy hlt => (hnext (seq k)).2.2.2.2 y hy hlt
  have hσ_anti : StrictAnti σ := strictAnti_nat_of_succ_lt hσ_succ
  have hσ_tend : Tendsto σ atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin := compact_symm_finite_eigvals_ge T hcomp hsym hε
    let M : ℕ := hfin.toFinset.card
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hσ_pos n)]
    by_contra hge
    have hle : ε ≤ σ n := le_of_not_gt hge
    have himg : Finset.image σ (Finset.range (M + 1)) ⊆ hfin.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hkn : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
      exact hfin.mem_toFinset.mpr
        ⟨hle.trans (hσ_anti.antitone hkn), hσ_mem k⟩
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hσ_anti.injective, Finset.card_range] at hcard
    exact absurd hcard (Nat.not_succ_le_self M)
  have hσ_surj : ∀ ν ∈ S, ∃ m, ν = σ m := by
    intro ν hν
    obtain ⟨N, hN⟩ := (tendsto_order.mp hσ_tend).2 ν (heig_pos ν hν) |>.exists_forall_of_atTop
    have hex : ∃ m, σ m < ν := ⟨N, hN N le_rfl⟩
    let m0 := Nat.find hex
    have hm0 : σ m0 < ν := Nat.find_spec hex
    cases hm0_eq : m0 with
    | zero =>
      have : σ 0 < ν := hm0_eq ▸ hm0
      exact absurd (hs0max ν hν) (not_le_of_gt this)
    | succ k =>
      have hlt_m0 : k < m0 := by omega
      have hk_ge : ν ≤ σ k := le_of_not_gt (Nat.find_min hex hlt_m0)
      rcases eq_or_lt_of_le hk_ge with heq | hlt
      · exact ⟨k, heq⟩
      · have hle := hσ_max k ν hν hlt
        have hlt' : σ (k + 1) < ν := hm0_eq ▸ hm0
        linarith
  exact ⟨σ, hσ_pos, hσ_anti, hσ_mem, hσ_surj, hσ_tend⟩

private theorem orthonormal_tendsto_of_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e)
    (horth : ∀ z : H, (∀ k : ℕ, @inner ℝ H _ z (e k) = 0) → z = 0) (x : H) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, @inner ℝ H _ x (e k) • e k)
      atTop (nhds x) := by
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range e)
  have hV_dense : V.topologicalClosure = ⊤ := by
    have _ : V.topologicalClosure.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace V.topologicalClosure
    have hbot : V.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      refine horth z (fun k => ?_)
      have hmem : e k ∈ V.topologicalClosure :=
        V.le_topologicalClosure (Submodule.subset_span (mem_range_self k))
      rw [real_inner_comm]
      exact hz (e k) hmem
    have h1 := Submodule.orthogonal_orthogonal (K := V.topologicalClosure)
    rw [hbot, Submodule.bot_orthogonal_eq_top] at h1
    exact h1.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx_mem : x ∈ closure (V : Set H) := by
    change x ∈ (V.topologicalClosure : Set H)
    rw [hV_dense]; trivial
  obtain ⟨y, hyV, hyd⟩ := Metric.mem_closure_iff.mp hx_mem ε hε
  have hexN : ∃ N : ℕ, y ∈ Submodule.span ℝ (e '' (Finset.range N : Set ℕ)) := by
    refine Submodule.span_induction (p := fun w _ =>
      ∃ N : ℕ, w ∈ Submodule.span ℝ (e '' (Finset.range N : Set ℕ))) ?_ ?_ ?_ ?_ hyV
    · rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_self k)), rfl⟩⟩
    · exact ⟨0, Submodule.zero_mem _⟩
    · rintro a b _ _ ⟨N1, h1⟩ ⟨N2, h2⟩
      refine ⟨max N1 N2, Submodule.add_mem _ (Submodule.span_mono ?_ h1)
        (Submodule.span_mono ?_ h2)⟩
      · exact image_mono (Finset.coe_subset.mpr (Finset.range_mono (le_max_left _ _)))
      · exact image_mono (Finset.coe_subset.mpr (Finset.range_mono (le_max_right _ _)))
    · rintro c a _ ⟨N1, h1⟩
      exact ⟨N1, Submodule.smul_mem _ c h1⟩
  obtain ⟨N, hN⟩ := hexN
  refine ⟨N, fun n hn => ?_⟩
  let pn : H := ∑ k ∈ Finset.range n, @inner ℝ H _ x (e k) • e k
  have hrem_orth : ∀ k ∈ Finset.range n, @inner ℝ H _ (x - pn) (e k) = 0 := by
    intro k hk
    rw [inner_sub_left, sum_inner]
    have hsum : ∑ j ∈ Finset.range n, @inner ℝ H _ (@inner ℝ H _ x (e j) • e j) (e k) =
        @inner ℝ H _ x (e k) := by
      trans ∑ j ∈ Finset.range n, if j = k then @inner ℝ H _ x (e k) else 0
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left]
        by_cases hjk : j = k
        · subst hjk; simp [he.1 j]
        · simp [hjk, he.2 hjk]
      · simp [hk]
    rw [hsum, sub_self]
  have hdiff_mem : pn - y ∈ Submodule.span ℝ (e '' (Finset.range n : Set ℕ)) := by
    refine Submodule.sub_mem _ ?_ (Submodule.span_mono
      (image_mono (Finset.coe_subset.mpr (Finset.range_mono hn))) hN)
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
  have horth_diff : @inner ℝ H _ (x - pn) (pn - y) = 0 := by
    refine Submodule.span_induction (p := fun w _ => @inner ℝ H _ (x - pn) w = 0)
      ?_ (inner_zero_right _) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hdiff_mem
    rintro _ ⟨k, hk, rfl⟩
    exact hrem_orth k (Finset.mem_coe.mp hk)
  have hpyth : ‖x - y‖ ^ 2 = ‖x - pn‖ ^ 2 + ‖pn - y‖ ^ 2 := by
    have heq : x - y = (x - pn) + (pn - y) := by abel
    rw [heq, norm_add_sq_real, horth_diff]
    ring
  rw [dist_eq_norm, norm_sub_rev]
  rw [dist_eq_norm] at hyd
  have hle : ‖x - pn‖ ≤ ‖x - y‖ := by
    nlinarith [sq_nonneg ‖pn - y‖, norm_nonneg (x - pn), norm_nonneg (x - y)]
  exact hle.trans_lt hyd

private theorem compact_pos_spectral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (T : H →L[ℝ] H) (hcomp : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (hpos : ∀ x : H, x ≠ 0 → 0 < @inner ℝ H _ x (T x)) :
    ∃ (ν : ℕ → ℝ) (e : ℕ → H),
      (∀ k, 0 < ν k) ∧
      Antitone ν ∧
      Tendsto ν atTop (nhds 0) ∧
      (∀ k, T (e k) = ν k • e k) ∧
      Orthonormal ℝ e ∧
      (∀ x : H, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ H _ x (e k) • e k)
        atTop (nhds x)) ∧
      (∀ x : H, x ≠ 0 → (∀ y : H, T y = ν 0 • y → ∃ c : ℝ, y = c • x) → ν 1 < ν 0) := by
  obtain ⟨σ, hσ_pos, hσ_anti, hσ_eig, hσ_surj, hσ_tend⟩ :=
    compact_pos_strictAnti_eigvals hinf T hcomp hsym hpos
  let E : ℕ → Submodule ℝ H := fun m => Module.End.eigenspace T.toLinearMap (σ m)
  have hE_fd : ∀ m, FiniteDimensional ℝ (E m) :=
    fun m => T.finite_dimensional_eigenspace hcomp (σ m) (hσ_pos m).ne'
  let d : ℕ → ℕ := fun m => Module.finrank ℝ (E m)
  have hd_pos : ∀ m, 0 < d m := by
    intro m
    have _ : Nontrivial (E m) := by
      obtain ⟨v, hv1, hv2⟩ := (hσ_eig m).exists_hasEigenvector
      rw [Module.End.mem_genEigenspace_one] at hv1
      exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨v, Module.End.mem_eigenspace_iff.mpr hv1⟩,
        fun h => hv2 (congr_arg Subtype.val h).symm⟩
    exact Module.finrank_pos
  let b : ∀ m, OrthonormalBasis (Fin (d m)) ℝ (E m) :=
    fun m => stdOrthonormalBasis ℝ (E m)
  let D : ℕ → ℕ := fun m => ∑ r ∈ Finset.range m, d r
  have hD_succ : ∀ m, D (m + 1) = D m + d m := fun m => Finset.sum_range_succ d m
  have hD_mono : StrictMono D := strictMono_nat_of_lt_succ fun m => by
    rw [hD_succ]; exact Nat.lt_add_of_pos_right (hd_pos m)
  have hD_gt : ∀ k, ∃ m, k < D (m + 1) := fun k => by
    refine ⟨k, ?_⟩
    have hge : ∀ n, n ≤ D n := fun n => by
      induction n with
      | zero => simp [D]
      | succ r ih => rw [hD_succ]; have := hd_pos r; omega
    have := hge (k + 1); omega
  let idx : ℕ → ℕ := fun k => Nat.find (hD_gt k)
  have hidx_hi : ∀ k, k < D (idx k + 1) := fun k => Nat.find_spec (hD_gt k)
  have hidx_lo : ∀ k, D (idx k) ≤ k := by
    intro k
    cases h : idx k with
    | zero => simp [D]
    | succ r =>
      have hlt_idx : r < idx k := by omega
      exact le_of_not_gt (Nat.find_min (hD_gt k) hlt_idx)
  have hidx_mono : Monotone idx := by
    intro j k hjk
    by_contra hgt
    have hle : idx k + 1 ≤ idx j := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    have h1 : k < D (idx k + 1) := hidx_hi k
    have h2 : D (idx k + 1) ≤ D (idx j) := hD_mono.monotone hle
    have h3 : D (idx j) ≤ j := hidx_lo j
    omega
  have hoff_lt : ∀ k, k - D (idx k) < d (idx k) := fun k => by
    have h1 := hidx_hi k; have h2 := hidx_lo k; rw [hD_succ] at h1; omega
  let ν : ℕ → ℝ := fun k => σ (idx k)
  let e : ℕ → H := fun k => (b (idx k) ⟨k - D (idx k), hoff_lt k⟩ : H)
  have hidx_tend : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨D M, fun k hk => ?_⟩
    by_contra hlt
    have hle : idx k + 1 ≤ M := Nat.succ_le_of_lt (lt_of_not_ge hlt)
    have h1 := hidx_hi k
    have h2 := hD_mono.monotone hle
    omega
  have he_eig : ∀ k, T (e k) = ν k • e k := fun k =>
    Module.End.mem_eigenspace_iff.mp (b (idx k) ⟨k - D (idx k), hoff_lt k⟩).2
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hmi : idx j = idx k
    · by_cases hjk : j = k
      · subst hjk
        have hn := (b (idx j)).orthonormal.1 ⟨j - D (idx j), hoff_lt j⟩
        simp [e, show ‖(b (idx j) ⟨j - D (idx j), hoff_lt j⟩ : H)‖ = 1 from hn]
      · have hne_off : k - D (idx k) ≠ j - D (idx j) := by
          intro heq
          have hj : D (idx k) ≤ j := hmi ▸ hidx_lo j
          have hk : D (idx k) ≤ k := hidx_lo k
          rw [hmi] at heq
          exact hjk (by omega)
        have hsub : @inner ℝ (E (idx j)) _
            (b (idx j) ⟨j - D (idx j), hoff_lt j⟩)
            (b (idx j) ⟨k - D (idx k), hmi ▸ hoff_lt k⟩) = 0 :=
          (b (idx j)).orthonormal.2 (fun h => hne_off (congr_arg Fin.val h).symm)
        have hval : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (hk1 : k - D m2 < d m2),
            (b m2 ⟨k - D m2, hk1⟩ : H) = (b m1 ⟨k - D m2, hm ▸ hk1⟩ : H) := by
          rintro m1 _ rfl _; rfl
        have hval' := hval (idx j) (idx k) hmi (hoff_lt k)
        simp only [e, hjk, if_false, hval']
        exact hsub
    · have hjk : j ≠ k := fun h => hmi (congr_arg idx h)
      simp only [hjk, if_false]
      exact hsym.orthogonalFamily_eigenspaces (hσ_anti.injective.ne hmi)
        (b (idx j) _) (b (idx k) _)
  have hidx_of_range : ∀ m (i : Fin (d m)), idx (D m + i.1) = m := by
    intro m i
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' (hD_gt (D m + i.1)) (by rw [hD_succ]; omega)
    · by_contra hlt
      have hle : idx (D m + i.1) + 1 ≤ m := Nat.succ_le_of_lt (lt_of_not_ge hlt)
      have h1 := hidx_hi (D m + i.1)
      have h2 := hD_mono.monotone hle
      omega
  have he_complete : ∀ z : H, (∀ k, @inner ℝ H _ z (e k) = 0) → z = 0 := by
    intro z hz
    have hmem : z ∈ (⨆ μ : ℝ, Module.End.eigenspace T.toLinearMap μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.iSup_induction (fun μ => Module.End.eigenspace T.toLinearMap μ)
        (motive := fun w => @inner ℝ H _ w z = 0) hw (fun μ u hu => ?_) (inner_zero_left z)
        (fun u1 u2 h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
      by_cases hu0 : u = 0
      · simp [hu0]
      · have heig : Module.End.HasEigenvalue T.toLinearMap μ :=
          Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, hu0⟩
        obtain ⟨m, rfl⟩ := hσ_surj μ heig
        have hrepr := (b m).sum_repr ⟨u, hu⟩
        have hu_eq : u = ∑ i : Fin (d m), ((b m).repr ⟨u, hu⟩ i) • (b m i : H) := by
          have := congr_arg Subtype.val hrepr
          simpa using this.symm
        rw [hu_eq, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left, real_inner_comm]
        have hk : e (D m + i.1) = (b m i : H) := by
          have haux : ∀ (m' : ℕ) (hm : m' = m) (hlt : D m + i.1 - D m' < d m'),
              (b m' ⟨D m + i.1 - D m', hlt⟩ : H) = (b m i : H) := by
            rintro _ rfl hlt
            congr 2
            exact Fin.ext (Nat.add_sub_cancel_left _ _)
          exact haux (idx (D m + i.1)) (hidx_of_range m i) (hoff_lt (D m + i.1))
        rw [← hk, hz (D m + i.1), mul_zero]
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsym, Submodule.mem_bot] at hmem
    exact hmem
  have hidx0 : idx 0 = 0 := hidx_of_range 0 ⟨0, hd_pos 0⟩
  refine ⟨ν, e, fun k => hσ_pos (idx k), hσ_anti.antitone.comp_monotone hidx_mono,
    hσ_tend.comp hidx_tend, he_eig, he_orth,
    orthonormal_tendsto_of_dense he_orth he_complete, ?_⟩
  intro x hx0 h1d
  have hd0 : Module.finrank ℝ (E 0) = 1 := by
    have hle : Module.finrank ℝ (E 0) ≤ 1 := by
      have hsub : E 0 ≤ Submodule.span ℝ {x} := by
        intro y hy
        rw [Module.End.mem_eigenspace_iff] at hy
        obtain ⟨c, rfl⟩ := h1d y (by simpa [ν, hidx0] using hy)
        exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      exact (Submodule.finrank_mono (s := E 0) (t := Submodule.span ℝ {x}) hsub).trans
        (finrank_span_singleton hx0).le
    have hge : 0 < Module.finrank ℝ (E 0) := hd_pos 0
    omega
  have hD1 : D 1 = 1 := by simp [D, d, hd0]
  have hidx1 : idx 1 = 1 := by
    have := hidx_of_range 1 ⟨0, hd_pos 1⟩
    simpa [hD1] using this
  change σ (idx 1) < σ (idx 0)
  rw [hidx1, hidx0]
  exact hσ_anti Nat.zero_lt_one

private theorem orthog_zero_ball5 (f : Lp ℝ 2 muB)
    (horth : ∀ φ : Eucl 5 → ℝ, IsTestFunction ball5 φ → ∫ x in ball5, (f : Eucl 5 → ℝ) x * φ x =
      0) :
    f = 0 := by
  let K : ℕ → Set (Eucl 5) := fun n => Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 2))
  have hKc : ∀ n, IsCompact (K n) := fun _ => isCompact_closedBall _ _
  have hKs : ∀ n, K n ⊆ ball5 := fun n =>
    Metric.closedBall_subset_ball (by
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
  have hKu : (⋃ n, K n) = ball5 := by
    ext x
    simp only [K, ball5, mem_iUnion, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      refine ⟨n, ?_⟩
      have h1 : 0 < 1 - ‖x‖ := by linarith
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ h1).mp hn
        nlinarith
      linarith
  exact orthog_zero_of_dense_test Metric.isOpen_ball volume_ball5_lt_top K hKc hKs hKu f
    (fun φ h1 h2 h3 => horth φ ⟨h1, h2, h3⟩)

private abbrev L2B : Type := Lp ℝ 2 muB

private abbrev GradB : Type := PiLp 2 (fun _ : Fin 5 => L2B)

private noncomputable def testValLp (u : Eucl 5 → ℝ) (hu : IsTestFunction ball5 u) : L2B :=
  (test_memLp hu 2).toLp u

private noncomputable def testGradLp (u : Eucl 5 → ℝ) (hu : IsTestFunction ball5 u) : GradB :=
  WithLp.toLp 2 (fun i : Fin 5 =>
    (test_memLp (test_hasCompactSupport_partialDeriv i hu) 2).toLp (partialDeriv i u))

private theorem l2b_norm_sq {u : Eucl 5 → ℝ} (hu : MemLp u 2 muB) :
    ‖hu.toLp u‖ ^ 2 = ∫ x in ball5, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  simp [hx, sq]

private theorem l2b_inner {u v : Eucl 5 → ℝ} (hu : MemLp u 2 muB) (hv : MemLp v 2 muB) :
    @inner ℝ L2B _ (hu.toLp u) (hv.toLp v) = ∫ x in ball5, u x * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem gradB_norm_sq (g : GradB) :
    ‖g‖ ^ 2 = ∑ i : Fin 5, ‖g i‖ ^ 2 := by
  exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 => L2B) g

private theorem testVal_le_two_testGrad {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    ‖testValLp u hu‖ ≤ 2 * ‖testGradLp u hu‖ := by
  have hsq : ‖testValLp u hu‖ ^ 2 ≤ (2 * ‖testGradLp u hu‖) ^ 2 := by
    have hv_sq : ‖testValLp u hu‖ ^ 2 = ∫ x in ball5, (u x) ^ 2 := l2b_norm_sq (test_memLp hu 2)
    rw [hv_sq, mul_pow, gradB_norm_sq]
    have h0 : ‖(testGradLp u hu) 0‖ ^ 2 ≤ ∑ i : Fin 5, ‖(testGradLp u hu) i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 5 => ‖(testGradLp u hu) i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    have hd0 : ‖(testGradLp u hu) 0‖ ^ 2 = ∫ x in ball5, (partialDeriv 0 u x) ^ 2 :=
      l2b_norm_sq (test_memLp (test_hasCompactSupport_partialDeriv 0 hu) 2)
    have hp := poincare_test hu
    norm_num
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private theorem isTest_zero : IsTestFunction ball5 (0 : Eucl 5 → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private theorem isTest_add {u v : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u)
    (hv : IsTestFunction ball5 v) : IsTestFunction ball5 (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, (tsupport_add u v).trans (union_subset hu.2.2 hv.2.2)⟩

private theorem isTest_smul (c : ℝ) {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    IsTestFunction ball5 (c • u) :=
  ⟨contDiff_const.smul hu.1, hu.2.1.smul_left, (tsupport_smul_subset_right (fun _ =>
    c) u).trans hu.2.2⟩

private theorem isTest_sub {u v : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u)
    (hv : IsTestFunction ball5 v) : IsTestFunction ball5 (u - v) := by
  have heq : u - v = u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  rw [heq]; exact isTest_add hu (isTest_smul (-1) hv)

private theorem partialDeriv_add {u v : Eucl 5 → ℝ} (i : Fin 5) {x : Eucl 5}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (u + v) x = partialDeriv i u x + partialDeriv i v x := by
  simp [partialDeriv, fderiv_add hu hv]

private theorem partialDeriv_smul (c : ℝ) {u : Eucl 5 → ℝ} (i : Fin 5) {x : Eucl 5}
    (hu : DifferentiableAt ℝ u x) :
    partialDeriv i (c • u) x = c * partialDeriv i u x := by
  simp [partialDeriv, fderiv_const_smul hu]

private theorem partialDeriv_sub {u v : Eucl 5 → ℝ} (i : Fin 5) {x : Eucl 5}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (u - v) x = partialDeriv i u x - partialDeriv i v x := by
  simp [partialDeriv, fderiv_sub hu hv]

private theorem testGradLp_add {u v : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u)
    (hv : IsTestFunction ball5 v) :
    testGradLp (u + v) (isTest_add hu hv) = testGradLp u hu + testGradLp v hv := by
  ext i : 1
  change (test_memLp (test_hasCompactSupport_partialDeriv i (isTest_add hu hv)) 2).toLp _ =
    (test_memLp (test_hasCompactSupport_partialDeriv i hu) 2).toLp _ +
      (test_memLp (test_hasCompactSupport_partialDeriv i hv) 2).toLp _
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => partialDeriv_add i
    ((hu.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x)
    ((hv.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x))

private theorem testGradLp_smul (c : ℝ) {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    testGradLp (c • u) (isTest_smul c hu) = c • testGradLp u hu := by
  ext i : 1
  change (test_memLp (test_hasCompactSupport_partialDeriv i (isTest_smul c hu)) 2).toLp _ =
    c • (test_memLp (test_hasCompactSupport_partialDeriv i hu) 2).toLp _
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => partialDeriv_smul c i
    ((hu.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x))

private theorem testGradLp_sub {u v : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u)
    (hv : IsTestFunction ball5 v) :
    testGradLp (u - v) (isTest_sub hu hv) = testGradLp u hu - testGradLp v hv := by
  ext i : 1
  change (test_memLp (test_hasCompactSupport_partialDeriv i (isTest_sub hu hv)) 2).toLp _ =
    (test_memLp (test_hasCompactSupport_partialDeriv i hu) 2).toLp _ -
      (test_memLp (test_hasCompactSupport_partialDeriv i hv) 2).toLp _
  rw [← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => partialDeriv_sub i
    ((hu.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x)
    ((hv.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x))

private noncomputable def H01Sub : Submodule ℝ GradB :=
  (Submodule.span ℝ
    {g : GradB | ∃ (u : Eucl 5 → ℝ) (hu : IsTestFunction ball5 u), testGradLp u hu = g}
      ).topologicalClosure

private theorem mem_H01Sub_iff (g : GradB) :
    g ∈ H01Sub ↔ ∃ u : ℕ → Eucl 5 → ℝ, ∃ hu : ∀ n, IsTestFunction ball5 (u n),
      Tendsto (fun n => testGradLp (u n) (hu n)) atTop (nhds g) := by
  let S : Set GradB := {h | ∃ (u : Eucl 5 → ℝ) (hu : IsTestFunction ball5 u), testGradLp u hu = h}
  have hspan : (Submodule.span ℝ S : Set GradB) = S := by
    refine Subset.antisymm ?_ Submodule.subset_span
    intro h hh
    refine Submodule.span_induction (p := fun w _ => w ∈ S) (fun _ hw => hw)
      ⟨0, isTest_zero, by
        ext i : 1
        change (test_memLp (test_hasCompactSupport_partialDeriv i isTest_zero) 2).toLp _ = 0
        exact Lp.ext_iff.mpr ((test_memLp (test_hasCompactSupport_partialDeriv i isTest_zero)
          2).coeFn_toLp.trans ((Lp.coeFn_zero ℝ 2 muB).trans
            (ae_of_all _ fun x => by simp [partialDeriv])).symm)⟩
      (fun _ _ _ _ ha hb => by
        rcases ha with ⟨u, hu, rfl⟩; rcases hb with ⟨v, hv, rfl⟩
        exact ⟨u + v, isTest_add hu hv, testGradLp_add hu hv⟩)
      (fun c _ _ ha => by
        rcases ha with ⟨u, hu, rfl⟩
        exact ⟨c • u, isTest_smul c hu, testGradLp_smul c hu⟩) hh
  have hcl : (H01Sub : Set GradB) = closure S := by
    change closure (Submodule.span ℝ S : Set GradB) = closure S
    rw [hspan]
  constructor
  · intro hg
    have hgc : g ∈ closure S := hcl ▸ hg
    have hex : ∀ n : ℕ, ∃ (u : Eucl 5 → ℝ) (hu : IsTestFunction ball5 u),
        dist (testGradLp u hu) g < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨y, ⟨u, hu, rfl⟩, hyd⟩ := Metric.mem_closure_iff.mp hgc (1 / ((n : ℝ) + 1))
        (by positivity)
      exact ⟨u, hu, dist_comm g _ ▸ hyd⟩
    choose u hu hd using hex
    refine ⟨u, hu, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => (hd n).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hN
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  · rintro ⟨u, hu, ht⟩
    change g ∈ (H01Sub : Set GradB)
    rw [hcl]
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨u n, hu n, rfl⟩)

private theorem testGradLp_mem_H01Sub {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    testGradLp u hu ∈ H01Sub :=
  (mem_H01Sub_iff _).mpr ⟨fun _ => u, fun _ => hu, tendsto_const_nhds⟩

private theorem val_exists_of_H01Sub (a : H01Sub) :
    ∃ f : L2B, ∀ (u : ℕ → Eucl 5 → ℝ) (hu : ∀ n, IsTestFunction ball5 (u n)),
      Tendsto (fun n => testGradLp (u n) (hu n)) atTop (nhds (a : GradB)) →
      Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds f) := by
  obtain ⟨u0, hu0, ht0⟩ := (mem_H01Sub_iff a.1).mp a.2
  have hcauchy : CauchySeq (fun n => testValLp (u0 n) (hu0 n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht0.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hsub : testValLp (u0 m) (hu0 m) - testValLp (u0 n) (hu0 n) =
        testValLp (u0 m - u0 n) (isTest_sub (hu0 m) (hu0 n)) :=
      (MemLp.toLp_sub (test_memLp (hu0 m) 2) (test_memLp (hu0 n) 2)).symm
    rw [dist_eq_norm, hsub]
    have hle := testVal_le_two_testGrad (isTest_sub (hu0 m) (hu0 n))
    rw [testGradLp_sub (hu0 m) (hu0 n), ← dist_eq_norm] at hle
    have hlt : dist (testGradLp (u0 m) (hu0 m)) (testGradLp (u0 n) (hu0 n)) < ε / 2 :=
      hN m hm n hn
    linarith
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f, fun u hu ht => ?_⟩
  have hdiff : Tendsto (fun n => ‖testValLp (u n) (hu n) - testValLp (u0 n) (hu0 n)‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by
        have hsub0 : Tendsto (fun n => testGradLp (u n) (hu n) - testGradLp (u0 n) (hu0 n))
            atTop (nhds 0) := by simpa using ht.sub ht0
        have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp hsub0).const_mul 2
        rw [mul_zero] at h0; exact h0)
    have hsub : testValLp (u n) (hu n) - testValLp (u0 n) (hu0 n) =
        testValLp (u n - u0 n) (isTest_sub (hu n) (hu0 n)) := (MemLp.toLp_sub _ _).symm
    rw [hsub]
    have hle := testVal_le_two_testGrad (isTest_sub (hu n) (hu0 n))
    rwa [testGradLp_sub] at hle
  have h0 : Tendsto (fun n => testValLp (u n) (hu n) - testValLp (u0 n) (hu0 n))
      atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  simpa using h0.add hf

private noncomputable def valFn (a : H01Sub) : L2B :=
  Classical.choose (val_exists_of_H01Sub a)

private theorem valFn_tendsto (a : H01Sub) {u : ℕ → Eucl 5 → ℝ}
    (hu : ∀ n, IsTestFunction ball5 (u n))
    (ht : Tendsto (fun n => testGradLp (u n) (hu n)) atTop (nhds (a : GradB))) :
    Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (valFn a)) :=
  Classical.choose_spec (val_exists_of_H01Sub a) u hu ht

private theorem valFn_test {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    valFn ⟨testGradLp u hu, testGradLp_mem_H01Sub hu⟩ = testValLp u hu :=
  tendsto_nhds_unique (valFn_tendsto _ (fun _ => hu) tendsto_const_nhds) tendsto_const_nhds

private theorem valFn_norm_le (a : H01Sub) : ‖valFn a‖ ≤ 2 * ‖a‖ := by
  obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
  have hv := (valFn_tendsto a hu ht).norm
  have hg : Tendsto (fun n => 2 * ‖testGradLp (u n) (hu n)‖) atTop (nhds (2 * ‖a‖)) :=
    ht.norm.const_mul 2
  exact le_of_tendsto_of_tendsto hv hg (Eventually.of_forall fun n =>
    testVal_le_two_testGrad (hu n))

private theorem valFn_add (a b : H01Sub) : valFn (a + b) = valFn a + valFn b := by
  obtain ⟨u, hu, htu⟩ := (mem_H01Sub_iff a.1).mp a.2
  obtain ⟨v, hv, htv⟩ := (mem_H01Sub_iff b.1).mp b.2
  have htab : Tendsto (fun n => testGradLp (u n + v n) (isTest_add (hu n) (hv n)))
      atTop (nhds ((a + b : H01Sub) : GradB)) :=
    (htu.add htv).congr fun n => (testGradLp_add (hu n) (hv n)).symm
  have hvab := valFn_tendsto (a + b) (fun n => isTest_add (hu n) (hv n)) htab
  have hsum : (fun n => testValLp (u n + v n) (isTest_add (hu n) (hv n))) =
      fun n => testValLp (u n) (hu n) + testValLp (v n) (hv n) :=
    funext fun n => MemLp.toLp_add _ _
  rw [hsum] at hvab
  exact tendsto_nhds_unique hvab ((valFn_tendsto a hu htu).add (valFn_tendsto b hv htv))

private theorem valFn_smul (c : ℝ) (a : H01Sub) : valFn (c • a) = c • valFn a := by
  obtain ⟨u, hu, htu⟩ := (mem_H01Sub_iff a.1).mp a.2
  have htca : Tendsto (fun n => testGradLp (c • u n) (isTest_smul c (hu n)))
      atTop (nhds ((c • a : H01Sub) : GradB)) :=
    (htu.const_smul c).congr fun n => (testGradLp_smul c (hu n)).symm
  have hvca := valFn_tendsto (c • a) (fun n => isTest_smul c (hu n)) htca
  have hsm : (fun n => testValLp (c • u n) (isTest_smul c (hu n))) =
      fun n => c • testValLp (u n) (hu n) :=
    funext fun n => MemLp.toLp_const_smul _ _
  rw [hsm] at hvca
  exact tendsto_nhds_unique hvca ((valFn_tendsto a hu htu).const_smul c)

private noncomputable def valCLM : H01Sub →L[ℝ] L2B :=
  LinearMap.mkContinuous
    { toFun := valFn
      map_add' := valFn_add
      map_smul' := valFn_smul }
    2 valFn_norm_le

private theorem valCLM_ibp (a : H01Sub) (i : Fin 5) {φ : Eucl 5 → ℝ}
    (hφ : IsTestFunction ball5 φ) :
    ∫ x in ball5, (valCLM a : Eucl 5 → ℝ) x * partialDeriv i φ x =
      - ∫ x in ball5, ((a.1 i : L2B) : Eucl 5 → ℝ) x * φ x := by
  obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
  have hv : Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (valCLM a)) :=
    valFn_tendsto a hu ht
  have hgi : Tendsto (fun n => (testGradLp (u n) (hu n)) i) atTop (nhds (a.1 i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => L2B) i).continuousAt.tendsto.comp ht
  let dφLp : L2B := testValLp (partialDeriv i φ) (test_hasCompactSupport_partialDeriv i hφ)
  let φLp : L2B := testValLp φ hφ
  have h1 : Tendsto (fun n => @inner ℝ L2B _ (testValLp (u n) (hu n)) dφLp) atTop
      (nhds (@inner ℝ L2B _ (valCLM a) dφLp)) := hv.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => - @inner ℝ L2B _ ((testGradLp (u n) (hu n)) i) φLp) atTop
      (nhds (- @inner ℝ L2B _ (a.1 i) φLp)) := (hgi.inner tendsto_const_nhds).neg
  have heq_n : ∀ n, @inner ℝ L2B _ (testValLp (u n) (hu n)) dφLp =
      - @inner ℝ L2B _ ((testGradLp (u n) (hu n)) i) φLp := fun n => by
    have hl1 : @inner ℝ L2B _ (testValLp (u n) (hu n)) dφLp =
        ∫ x in ball5, u n x * partialDeriv i φ x :=
      l2b_inner (test_memLp (hu n) 2) (test_memLp (test_hasCompactSupport_partialDeriv i hφ) 2)
    have hr1 : @inner ℝ L2B _ ((testGradLp (u n) (hu n)) i) φLp =
        ∫ x in ball5, partialDeriv i (u n) x * φ x :=
      l2b_inner (test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2) (test_memLp hφ 2)
    rw [hl1, hr1]
    exact ibp_c1_test i ((hu n).1.of_le (by simp)) hφ
  have hlim : @inner ℝ L2B _ (valCLM a) dφLp = - @inner ℝ L2B _ (a.1 i) φLp :=
    tendsto_nhds_unique h1 (by simpa [heq_n] using h2)
  have hl : @inner ℝ L2B _ (valCLM a) dφLp =
      ∫ x in ball5, (valCLM a : Eucl 5 → ℝ) x * partialDeriv i φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(test_memLp (test_hasCompactSupport_partialDeriv i hφ) 2).coeFn_toLp]
      with x hx
    change ((dφLp : Eucl 5 → ℝ) x) * ((valCLM a : Eucl 5 → ℝ) x) = _
    rw [show (dφLp : Eucl 5 → ℝ) x = partialDeriv i φ x from hx, mul_comm]
  have hr : @inner ℝ L2B _ (a.1 i) φLp =
      ∫ x in ball5, ((a.1 i : L2B) : Eucl 5 → ℝ) x * φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(test_memLp hφ 2).coeFn_toLp] with x hx
    change ((φLp : Eucl 5 → ℝ) x) * (((a.1 i : L2B) : Eucl 5 → ℝ) x) = _
    rw [show (φLp : Eucl 5 → ℝ) x = φ x from hx, mul_comm]
  linarith

private theorem eLpNorm_tendsto_iff_toLp {u : ℕ → Eucl 5 → ℝ} {v : Eucl 5 → ℝ}
    (hu : ∀ n, MemLp (u n) 2 muB) (hv : MemLp v 2 muB) :
    Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 muB) atTop (nhds 0) ↔
      Tendsto (fun n => (hu n).toLp (u n)) atTop (nhds (hv.toLp v)) := by
  have hnorm : ∀ n, ‖(hu n).toLp (u n) - hv.toLp v‖ =
      (eLpNorm (fun x => u n x - v x) 2 muB).toReal := fun n => by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hu n).toLp (u n)) (hv.toLp v),
      (hu n).coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hfin : ∀ n, eLpNorm (fun x => u n x - v x) 2 muB ≠ ⊤ :=
    fun n => ((hu n).sub hv).eLpNorm_lt_top.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hnorm]
  constructor
  · intro ht
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  · intro ht
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n => ENNReal.ofReal_toReal (hfin n)

private theorem h01Sub_isH01 (a : H01Sub) :
    IsH01WithGrad ball5 (valCLM a : Eucl 5 → ℝ) (fun i => ((a.1 i : L2B) : Eucl 5 → ℝ)) := by
  obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
  have hv : Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (valCLM a)) :=
    valFn_tendsto a hu ht
  refine ⟨Lp.memLp (valCLM a), fun i => Lp.memLp (a.1 i),
    fun i φ hφ => valCLM_ibp a i hφ, u, hu, ?_, fun i => ?_⟩
  · refine (eLpNorm_tendsto_iff_toLp (fun n => test_memLp (hu n) 2)
      (Lp.memLp (valCLM a))).mpr ?_
    have heq : (Lp.memLp (valCLM a)).toLp (valCLM a) = valCLM a :=
      Lp.ext_iff.mpr (Lp.memLp (valCLM a)).coeFn_toLp
    rw [heq]; exact hv
  · refine (eLpNorm_tendsto_iff_toLp
      (fun n => test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2)
      (Lp.memLp (a.1 i))).mpr ?_
    have heq : (Lp.memLp (a.1 i)).toLp (a.1 i) = a.1 i :=
      Lp.ext_iff.mpr (Lp.memLp (a.1 i)).coeFn_toLp
    rw [heq]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 5 => L2B) i).continuousAt.tendsto.comp ht

private theorem isH01_to_H01Sub {v : Eucl 5 → ℝ} {g : Fin 5 → Eucl 5 → ℝ}
    (h : IsH01WithGrad ball5 v g) :
    ∃ a : H01Sub, valCLM a = h.1.toLp v ∧ ∀ i : Fin 5, a.1 i = (h.2.1 i).toLp (g i) := by
  obtain ⟨hv, hg, _, u, hu, hvu, hgu⟩ := h
  let gLp : GradB := WithLp.toLp 2 (fun i => (hg i).toLp (g i))
  have ht : Tendsto (fun n => testGradLp (u n) (hu n)) atTop (nhds gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n => ∑ i : Fin 5, ‖(testGradLp (u n) (hu n)) i - gLp i‖ ^ 2)
        atTop (nhds (∑ _ : Fin 5, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => by
        have hi := (eLpNorm_tendsto_iff_toLp
          (fun n => test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2) (hg i)).mp (hgu i)
        have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hi).pow 2
        rwa [zero_pow two_ne_zero] at h0
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    simp only [Finset.sum_const_zero, Real.sqrt_zero] at hrt
    refine hrt.congr fun n => ?_
    simp only [Function.comp_def]
    rw [← Real.sqrt_sq (norm_nonneg (testGradLp (u n) (hu n) - gLp)), gradB_norm_sq]
    rfl
  have hmem : gLp ∈ H01Sub := (mem_H01Sub_iff gLp).mpr ⟨u, hu, ht⟩
  refine ⟨⟨gLp, hmem⟩, ?_, fun _ => rfl⟩
  have hv1 : Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (valCLM ⟨gLp, hmem⟩)) :=
    valFn_tendsto ⟨gLp, hmem⟩ hu ht
  have hv2 : Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (hv.toLp v)) :=
    (eLpNorm_tendsto_iff_toLp (fun n => test_memLp (hu n) 2) hv).mp hvu
  exact tendsto_nhds_unique hv1 hv2

private theorem isClosed_H01Sub : IsClosed (H01Sub : Set GradB) :=
  Submodule.isClosed_topologicalClosure _

private noncomputable def resH01Fn (f : L2B) : H01Sub :=
  let _ : CompleteSpace H01Sub := isClosed_H01Sub.completeSpace_coe
  (InnerProductSpace.toDual ℝ H01Sub).symm ((innerSL ℝ f).comp valCLM)

private theorem resH01Fn_inner (f : L2B) (a : H01Sub) :
    @inner ℝ H01Sub _ (resH01Fn f) a = @inner ℝ L2B _ f (valCLM a) := by
  let _ : CompleteSpace H01Sub := isClosed_H01Sub.completeSpace_coe
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H01Sub) (x := a)
    (y := (innerSL ℝ f).comp valCLM)

private theorem resH01Fn_norm_le (f : L2B) : ‖resH01Fn f‖ ≤ 2 * ‖f‖ := by
  by_cases h0 : resH01Fn f = 0
  · rw [h0, norm_zero]; positivity
  · have hp : 0 < ‖resH01Fn f‖ := norm_pos_iff.mpr h0
    have hsq : ‖resH01Fn f‖ ^ 2 ≤ 2 * ‖f‖ * ‖resH01Fn f‖ := calc
      ‖resH01Fn f‖ ^ 2 = @inner ℝ H01Sub _ (resH01Fn f) (resH01Fn f) :=
          (real_inner_self_eq_norm_sq _).symm
      _ = @inner ℝ L2B _ f (valCLM (resH01Fn f)) := resH01Fn_inner f _
      _ ≤ ‖f‖ * ‖valCLM (resH01Fn f)‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (2 * ‖resH01Fn f‖) :=
          mul_le_mul_of_nonneg_left (valFn_norm_le _) (norm_nonneg f)
      _ = 2 * ‖f‖ * ‖resH01Fn f‖ := by ring
    nlinarith

private theorem resH01Fn_add (f g : L2B) : resH01Fn (f + g) = resH01Fn f + resH01Fn g :=
  ext_inner_right ℝ fun a => by
    rw [inner_add_left, resH01Fn_inner, resH01Fn_inner, resH01Fn_inner, inner_add_left]

private theorem resH01Fn_smul (c : ℝ) (f : L2B) : resH01Fn (c • f) = c • resH01Fn f :=
  ext_inner_right ℝ fun a => by
    rw [resH01Fn_inner, real_inner_smul_left, real_inner_smul_left (resH01Fn f) a c,
      resH01Fn_inner]

private noncomputable def resH01 : L2B →L[ℝ] H01Sub :=
  LinearMap.mkContinuous
    { toFun := resH01Fn
      map_add' := resH01Fn_add
      map_smul' := resH01Fn_smul }
    2 resH01Fn_norm_le

private theorem resH01_inner (f : L2B) (a : H01Sub) :
    @inner ℝ H01Sub _ (resH01 f) a = @inner ℝ L2B _ f (valCLM a) := resH01Fn_inner f a

private theorem resH01_norm_le (f : L2B) : ‖resH01 f‖ ≤ 2 * ‖f‖ := by
  by_cases h0 : resH01 f = 0
  · simp [h0]
  · have hp : 0 < ‖resH01 f‖ := norm_pos_iff.mpr h0
    have hsq : ‖resH01 f‖ ^ 2 ≤ 2 * ‖f‖ * ‖resH01 f‖ := by
      calc ‖resH01 f‖ ^ 2 = @inner ℝ H01Sub _ (resH01 f) (resH01 f) :=
            (real_inner_self_eq_norm_sq _).symm
        _ = @inner ℝ L2B _ f (valCLM (resH01 f)) := resH01_inner f (resH01 f)
        _ ≤ ‖f‖ * ‖valCLM (resH01 f)‖ := real_inner_le_norm _ _
        _ ≤ ‖f‖ * (2 * ‖resH01 f‖) :=
            mul_le_mul_of_nonneg_left (valFn_norm_le (resH01 f)) (norm_nonneg f)
        _ = 2 * ‖f‖ * ‖resH01 f‖ := by ring
    nlinarith

private noncomputable def dirichletT : L2B →L[ℝ] L2B :=
  valCLM.comp resH01

private theorem dirichletT_symm : dirichletT.toLinearMap.IsSymmetric := by
  intro f g
  change @inner ℝ L2B _ (valCLM (resH01 f)) g = @inner ℝ L2B _ f (valCLM (resH01 g))
  calc @inner ℝ L2B _ (valCLM (resH01 f)) g
      = @inner ℝ L2B _ g (valCLM (resH01 f)) := real_inner_comm _ _
    _ = @inner ℝ H01Sub _ (resH01 g) (resH01 f) := (resH01_inner g (resH01 f)).symm
    _ = @inner ℝ H01Sub _ (resH01 f) (resH01 g) := real_inner_comm _ _
    _ = @inner ℝ L2B _ f (valCLM (resH01 g)) := resH01_inner f (resH01 g)

private theorem dirichletT_pos (f : L2B) (hf : f ≠ 0) :
    0 < @inner ℝ L2B _ f (dirichletT f) := by
  change 0 < @inner ℝ L2B _ f (valCLM (resH01 f))
  rw [← resH01_inner f (resH01 f), real_inner_self_eq_norm_sq]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hf ?_)
  refine orthog_zero_ball5 f fun φ hφ => ?_
  have h1 := resH01_inner f ⟨testGradLp φ hφ, testGradLp_mem_H01Sub hφ⟩
  have h2 : valCLM ⟨testGradLp φ hφ, testGradLp_mem_H01Sub hφ⟩ = testValLp φ hφ := valFn_test hφ
  rw [h0, inner_zero_left, h2, L2.inner_def] at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [(test_memLp hφ 2).coeFn_toLp] with x hx
  change _ = ((testValLp φ hφ : Eucl 5 → ℝ) x) * ((f : Eucl 5 → ℝ) x)
  rw [show (testValLp φ hφ : Eucl 5 → ℝ) x = φ x from hx, mul_comm]

private theorem h01Sub_translate_sq_le (a : H01Sub) (h : Eucl 5) :
    ∫ x : Eucl 5,
        (ball5.indicator (valCLM a : Eucl 5 → ℝ) (x + h) -
          ball5.indicator (valCLM a : Eucl 5 → ℝ) x) ^ 2 ≤
      ‖h‖ ^ 2 * ‖a‖ ^ 2 := by
  let extL2 : L2B → Lp ℝ 2 (volume : Measure (Eucl 5)) := fun w =>
    ((memLp_indicator_iff_restrict ball5_meas).mpr (Lp.memLp w)).toLp
      (ball5.indicator (w : Eucl 5 → ℝ))
  have hext_dist : ∀ w1 w2 : L2B, ‖extL2 w1 - extL2 w2‖ = ‖w1 - w2‖ := fun w1 w2 => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have h1 : ((extL2 w1 - extL2 w2 : Lp ℝ 2 volume) : Eucl 5 → ℝ) =ᵐ[volume]
        ball5.indicator (fun x => (w1 : Eucl 5 → ℝ) x - (w2 : Eucl 5 → ℝ) x) := by
      filter_upwards [Lp.coeFn_sub (extL2 w1) (extL2 w2),
        ((memLp_indicator_iff_restrict ball5_meas).mpr (Lp.memLp w1)).coeFn_toLp,
        ((memLp_indicator_iff_restrict ball5_meas).mpr (Lp.memLp w2)).coeFn_toLp]
        with x ha hb hc
      rw [ha, Pi.sub_apply, hb, hc]
      by_cases hx : x ∈ ball5 <;> simp [hx]
    rw [eLpNorm_congr_ae h1, eLpNorm_indicator_eq_eLpNorm_restrict ball5_meas]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub w1 w2] with x hx
    rw [hx, Pi.sub_apply]
  have htr_norm : ∀ (g : Eucl 5 → ℝ) (hg : MemLp g 2 volume),
      ∫ x : Eucl 5, (g (x + h) - g x) ^ 2 =
        ‖((hg.comp_measurePreserving
          (measurePreserving_add_right volume h)).sub hg).toLp _‖ ^ 2 := by
    intro g hg
    let hm := (hg.comp_measurePreserving (measurePreserving_add_right volume h)).sub hg
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    simp [hx, sq]
  obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
  have hv : Tendsto (fun n => testValLp (u n) (hu n)) atTop (nhds (valCLM a)) :=
    valFn_tendsto a hu ht
  let gA : Eucl 5 → ℝ := ball5.indicator (valCLM a : Eucl 5 → ℝ)
  have hgA : MemLp gA 2 volume :=
    (memLp_indicator_iff_restrict ball5_meas).mpr (Lp.memLp (valCLM a))
  have hgAn : ∀ n, MemLp (u n) 2 volume :=
    fun n => (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2.1
  have hdiff_n : ∀ n,
      ‖((hgAn n).comp_measurePreserving (measurePreserving_add_right volume h) |>.sub (hgAn
        n)).toLp _ -
        ((hgA.comp_measurePreserving (measurePreserving_add_right volume h)).sub hgA).toLp _‖ ≤
      2 * ‖testValLp (u n) (hu n) - valCLM a‖ := by
    intro n
    let dn : Eucl 5 → ℝ := fun x => u n x - gA x
    have hdn : MemLp dn 2 volume := (hgAn n).sub hgA
    have hdn_sh : MemLp (fun x => dn (x + h)) 2 volume :=
      hdn.comp_measurePreserving (measurePreserving_add_right volume h)
    have hdn_norm : ‖hdn.toLp dn‖ = ‖testValLp (u n) (hu n) - valCLM a‖ := by
      rw [← hext_dist (testValLp (u n) (hu n)) (valCLM a)]
      congr 1
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hdn.coeFn_toLp, Lp.coeFn_sub (extL2 (testValLp (u n) (hu n)))
        (extL2 (valCLM a)),
        ((memLp_indicator_iff_restrict ball5_meas).mpr
          (Lp.memLp (testValLp (u n) (hu n)))).coeFn_toLp,
        hgA.coeFn_toLp,
        (ae_restrict_iff' ball5_meas).mp (test_memLp (hu n) 2).coeFn_toLp]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.sub_apply]
      change u n x - gA x = (extL2 (testValLp (u n) (hu n)) : Eucl 5 → ℝ) x -
        (extL2 (valCLM a) : Eucl 5 → ℝ) x
      rw [h3, h4]
      by_cases hx : x ∈ ball5
      · simp only [indicator_of_mem hx, sub_left_inj]; exact (h5 hx).symm
      · simp [indicator_of_notMem hx, test_zero_of_not_mem (hu n) hx]
    have hsh_norm : ‖hdn_sh.toLp _‖ = ‖hdn.toLp dn‖ := by
      have hsq : ∀ (f0 : Eucl 5 → ℝ) (hf0 : MemLp f0 2 volume),
          ‖hf0.toLp f0‖ = Real.sqrt (∫ x, (f0 x) ^ 2) := fun f0 hf0 => by
        rw [← Real.sqrt_sq (norm_nonneg (hf0.toLp f0)), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hf0.coeFn_toLp] with x hx; simp [hx, sq]
      rw [hsq (fun x => dn (x + h)) hdn_sh, hsq dn hdn,
        integral_add_right_eq_self (fun x => (dn x) ^ 2) h]
    let m1 := ((hgAn n).comp_measurePreserving
      (measurePreserving_add_right volume h)).sub (hgAn n)
    let m2 := (hgA.comp_measurePreserving (measurePreserving_add_right volume h)).sub hgA
    have heq_lp : m1.toLp _ - m2.toLp _ = hdn_sh.toLp _ - hdn.toLp dn := by
      have h1 : m1.toLp _ - m2.toLp _ = (m1.sub m2).toLp _ := (MemLp.toLp_sub m1 m2).symm
      have h2 : hdn_sh.toLp _ - hdn.toLp dn = (hdn_sh.sub hdn).toLp _ :=
        (MemLp.toLp_sub hdn_sh hdn).symm
      rw [h1, h2]
      refine (m1.sub m2).toLp_congr (hdn_sh.sub hdn) (ae_of_all _ fun x => ?_)
      change (u n (x + h) - u n x) - (gA (x + h) - gA x) = dn (x + h) - dn x
      simp only [dn]; ring
    rw [heq_lp]
    calc ‖hdn_sh.toLp _ - hdn.toLp dn‖ ≤ ‖hdn_sh.toLp _‖ + ‖hdn.toLp dn‖ := norm_sub_le _ _
      _ = 2 * ‖testValLp (u n) (hu n) - valCLM a‖ := by rw [hsh_norm, hdn_norm]; ring
  have hconv : Tendsto (fun n => ∫ x : Eucl 5, (u n (x + h) - u n x) ^ 2) atTop
      (nhds (∫ x : Eucl 5, (gA (x + h) - gA x) ^ 2)) := by
    have hgoal := htr_norm gA hgA
    change Tendsto _ atTop (nhds (∫ x, (gA (x + h) - gA x) ^ 2))
    rw [hgoal]
    refine ((Tendsto.norm ?_).pow 2).congr' (Eventually.of_forall fun n =>
      (htr_norm (u n) (hgAn n)).symm)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hdiff_n ?_
    have h0 : Tendsto (fun n => 2 * ‖testValLp (u n) (hu n) - valCLM a‖) atTop (nhds (2 * 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul 2
    simpa using h0
  have hrhs : Tendsto (fun n => ‖h‖ ^ 2 * ‖testGradLp (u n) (hu n)‖ ^ 2) atTop
      (nhds (‖h‖ ^ 2 * ‖a‖ ^ 2)) := (ht.norm.pow 2).const_mul (‖h‖ ^ 2)
  refine le_of_tendsto_of_tendsto hconv hrhs (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [gradB_norm_sq]
  have hsum : ∑ i : Fin 5, ‖(testGradLp (u n) (hu n)) i‖ ^ 2 =
      ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i (u n) x) ^ 2 :=
    Finset.sum_congr rfl fun i _ =>
      l2b_norm_sq (test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2)
  rw [hsum]
  exact translate_sq_test (hu n) h

private def subcube (n : ℕ) (α : Fin 5 → Fin n) : Set (Eucl 5) :=
  {x : Eucl 5 | ∀ i : Fin 5,
    -1 + 2 * (α i : ℝ) / (n : ℝ) ≤ x i ∧ x i < -1 + 2 * ((α i : ℝ) + 1) / (n : ℝ)}

private theorem subcube_meas (n : ℕ) (α : Fin 5 → Fin n) : MeasurableSet (subcube n α) := by
  have heq : subcube n α = ⋂ i : Fin 5, (fun x : Eucl 5 => x i) ⁻¹'
      Ico (-1 + 2 * (α i : ℝ) / (n : ℝ)) (-1 + 2 * ((α i : ℝ) + 1) / (n : ℝ)) := by
    ext x; simp [subcube]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).continuous.measurable)

private theorem subcube_vol {n : ℕ} (hn : 0 < n) (α : Fin 5 → Fin n) :
    (volume (subcube n α)).toReal = (2 / (n : ℝ)) ^ 5 := by
  have hvp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).symm
  let S : Set (Fin 5 → ℝ) := Set.univ.pi fun i : Fin 5 =>
    Ico (-1 + 2 * (α i : ℝ) / (n : ℝ)) (-1 + 2 * ((α i : ℝ) + 1) / (n : ℝ))
  have hpre : (MeasurableEquiv.toLp 2 (Fin 5 → ℝ)) ⁻¹' subcube n α = S := by
    ext p; simp [subcube, S]
  have hm : volume (subcube n α) = volume S := by
    rw [← hvp.measure_preimage (subcube_meas n α).nullMeasurableSet]
    congr 1
  rw [hm, show (volume : Measure (Fin 5 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi]
  simp_rw [Real.volume_Ico]
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : ∀ i : Fin 5,
      (-1 + 2 * ((α i : ℝ) + 1) / (n : ℝ)) - (-1 + 2 * (α i : ℝ) / (n : ℝ)) = 2 / (n : ℝ) :=
    fun i => by field_simp; ring
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]

private theorem subcube_disjoint (n : ℕ) {α β : Fin 5 → Fin n} (hne : α ≠ β) :
    Disjoint (subcube n α) (subcube n β) := by
  rw [Set.disjoint_left]
  intro x hxα hxβ
  refine hne (funext fun i => Fin.ext ?_)
  have h1 := hxα i; have h2 := hxβ i
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos (α i))
  have hlt1 : 2 * (α i : ℝ) < 2 * ((β i : ℝ) + 1) := by
    have : 2 * (α i : ℝ) / n < 2 * ((β i : ℝ) + 1) / n := by linarith
    exact (div_lt_div_iff_of_pos_right hn).mp this
  have hlt2 : 2 * (β i : ℝ) < 2 * ((α i : ℝ) + 1) := by
    have : 2 * (β i : ℝ) / n < 2 * ((α i : ℝ) + 1) / n := by linarith
    exact (div_lt_div_iff_of_pos_right hn).mp this
  have ha : (α i : ℝ) < (β i : ℝ) + 1 := by linarith
  have hb : (β i : ℝ) < (α i : ℝ) + 1 := by linarith
  have ha' : (α i : ℕ) < (β i : ℕ) + 1 := by exact_mod_cast ha
  have hb' : (β i : ℕ) < (α i : ℕ) + 1 := by exact_mod_cast hb
  omega

private theorem ball5_subset_subcubes {n : ℕ} (hn : 0 < n) :
    ball5 ⊆ ⋃ α : Fin 5 → Fin n, subcube n α := by
  intro x hx
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnx : ‖x‖ < 1 := by simpa [ball5] using hx
  have hcoord : ∀ i : Fin 5, -1 < x i ∧ x i < 1 := fun i =>
    abs_lt.mp ((norm_coord_le_eucl5 x i).trans_lt hnx)
  let k : Fin 5 → ℕ := fun i => Nat.floor ((x i + 1) * (n : ℝ) / 2)
  have hk_lt : ∀ i : Fin 5, k i < n := fun i => by
    have hnn : 0 ≤ (x i + 1) * (n : ℝ) / 2 := by
      have : 0 < x i + 1 := by linarith [(hcoord i).1]
      positivity
    rw [Nat.floor_lt hnn]
    have : (x i + 1) * (n : ℝ) < 2 * (n : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith [(hcoord i).2]) hnp
    linarith
  refine mem_iUnion.mpr ⟨fun i => ⟨k i, hk_lt i⟩, fun i => ?_⟩
  have hnn : 0 ≤ (x i + 1) * (n : ℝ) / 2 := by
    have : 0 < x i + 1 := by linarith [(hcoord i).1]
    positivity
  have hlo : (k i : ℝ) ≤ (x i + 1) * (n : ℝ) / 2 := Nat.floor_le hnn
  have hhi : (x i + 1) * (n : ℝ) / 2 < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · rw [show -1 + 2 * (k i : ℝ) / (n : ℝ) = (-n + 2 * (k i : ℝ)) / (n : ℝ) by field_simp,
      div_le_iff₀ hnp]
    linarith
  · rw [show -1 + 2 * ((k i : ℝ) + 1) / (n : ℝ) = (-n + 2 * ((k i : ℝ) + 1)) / (n : ℝ) by
      field_simp, lt_div_iff₀ hnp]
    linarith

private theorem subcube_avg_err {n : ℕ} (hn : 0 < n) (a : H01Sub) :
    let c : ℝ := ((n : ℝ) / 2) ^ 5
    ∫ x in ball5,
        ((valCLM a : Eucl 5 → ℝ) x -
          ∑ α : Fin 5 → Fin n,
            (c * ∫ y in ball5 ∩ subcube n α, (valCLM a : Eucl 5 → ℝ) y) *
              (subcube n α).indicator (1 : Eucl 5 → ℝ) x) ^ 2 ≤
      (640 / ((n : ℝ) ^ 2)) * ‖a‖ ^ 2 := by
  intro c
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < c := by positivity
  let g : Eucl 5 → ℝ := ball5.indicator (valCLM a : Eucl 5 → ℝ)
  have hg_mem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict ball5_meas).mpr (Lp.memLp (valCLM a))
  have hg_int_on : ∀ s : Set (Eucl 5), volume s < ⊤ → IntegrableOn g s volume := fun s hs => by
    let _ : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
    exact (hg_mem.restrict s).integrable one_le_two
  have hc_vol : ∀ α : Fin 5 → Fin n, (volume (subcube n α)).toReal = c⁻¹ := fun α => by
    rw [subcube_vol hn α]; simp only [c, ← inv_pow, inv_div]
  have hcube_fin : ∀ α : Fin 5 → Fin n, volume (subcube n α) < ⊤ := fun α => by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Eucl 5) 5) fun x hx => ?_)
      measure_closedBall_lt_top
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 5 ^ 2 := by
      rw [norm_sq_eucl]
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 5)), x i ^ 2 ≤ 1 := fun i _ => by
        have hi := hx i
        have h1 : -1 ≤ x i := by
          have : 0 ≤ 2 * (α i : ℝ) / (n : ℝ) := by positivity
          linarith
        have h2 : x i < 1 := by
          have hlt : ((α i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α i).2
          have : 2 * ((α i : ℝ) + 1) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hnp]; linarith
          linarith
        nlinarith
      have hsum1 : ∑ i : Fin 5, x i ^ 2 ≤ ∑ _ : Fin 5, (1 : ℝ) := Finset.sum_le_sum hle
      have h5 : (∑ _ : Fin 5, (1 : ℝ)) = 5 := by norm_num
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  let avg : (Fin 5 → Fin n) → ℝ := fun α => c * ∫ y in subcube n α, g y
  have havg_eq : ∀ α, avg α = c * ∫ y in ball5 ∩ subcube n α, (valCLM a : Eucl 5 → ℝ) y :=
    fun α => by
      simp only [avg, g]
      congr 1
      rw [integral_indicator ball5_meas, Measure.restrict_restrict ball5_meas, inter_comm]
  let box : Set (Eucl 5) := {h : Eucl 5 | ∀ i : Fin 5, |h i| ≤ 2 / (n : ℝ)}
  have hbox_meas : MeasurableSet box := by
    have heq : box = ⋂ i : Fin 5, (fun h : Eucl 5 =>
      h i) ⁻¹' Icc (-(2 / (n : ℝ))) (2 / (n : ℝ)) := by
      ext h; simp [box, abs_le]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).continuous.measurable)
  have hbox_vol : (volume box).toReal = (4 / (n : ℝ)) ^ 5 := by
    have hvp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 5)).symm
    let S : Set (Fin 5 → ℝ) := Set.univ.pi fun _ : Fin 5 => Icc (-(2 / (n : ℝ))) (2 / (n : ℝ))
    have hm : volume box = volume S := by
      rw [← hvp.measure_preimage hbox_meas.nullMeasurableSet]
      congr 1; ext p; simp only [box, S, mem_preimage, mem_ofPred_eq, abs_le, mem_univ_pi, mem_Icc]
      rfl
    rw [hm, show (volume : Measure (Fin 5 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    simp_rw [Real.volume_Icc]
    have hd : (2 / (n : ℝ)) - -(2 / (n : ℝ)) = 4 / (n : ℝ) := by ring
    simp_rw [hd]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hbox_fin : volume box < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Eucl 5) 10) fun h hh => ?_)
      measure_closedBall_lt_top
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖h‖ ^ 2 ≤ 10 ^ 2 := by
      rw [norm_sq_eucl]
      have h1 : (2 : ℝ) / n ≤ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_iff₀ hnp]; linarith
      have hsum4 : ∑ i : Fin 5, h i ^ 2 ≤ ∑ _ : Fin 5, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
        have := (hh i).trans h1; rw [← sq_abs]; nlinarith [abs_nonneg (h i)]
      have h20 : (∑ _ : Fin 5, (4 : ℝ)) = 20 := by norm_num
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hα_bound : ∀ α : Fin 5 → Fin n,
      ∫ x in subcube n α, (g x - avg α) ^ 2 ≤
        c * ∫ x in subcube n α, ∫ h in box, (g (x + h) - g x) ^ 2 := by
    intro α
    have hpt : ∀ x ∈ subcube n α, (g x - avg α) ^ 2 ≤
        c * ∫ y in subcube n α, (g y - g x) ^ 2 := by
      intro x _
      have hgy : IntegrableOn (fun y => g y - g x) (subcube n α) volume :=
        (hg_int_on _ (hcube_fin α)).sub (integrableOn_const (hs := (hcube_fin α).ne))
      have hgy2 : IntegrableOn (fun y => (g y - g x) ^ 2) (subcube n α) volume :=
        by
          let _ : IsFiniteMeasure (volume.restrict (subcube n α)) := ⟨by simpa using hcube_fin α⟩
          exact ((hg_mem.restrict (subcube n α)).sub (memLp_const (g x))).integrable_sq
      let m : ℝ := c * ∫ y in subcube n α, (g y - g x)
      have hm_eq : m = avg α - g x := by
        simp only [m, avg]
        rw [integral_sub (hg_int_on _ (hcube_fin α))
          (integrableOn_const (hs := (hcube_fin α).ne)),
          setIntegral_const, show volume.real (subcube n α) = c⁻¹ by rw [measureReal_def,
            hc_vol α],
          smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      have hnn : 0 ≤ ∫ y in subcube n α, ((g y - g x) - m) ^ 2 :=
        setIntegral_nonneg (subcube_meas n α) fun _ _ => sq_nonneg _
      have hexp : (fun y => ((g y - g x) - m) ^ 2) =
          fun y => ((g y - g x) ^ 2 - (2 * m) * (g y - g x)) + m ^ 2 := by ext y; ring
      have h12 : IntegrableOn (fun y => (g y - g x) ^ 2 - 2 * m * (g y - g x))
          (subcube n α) volume := hgy2.sub (hgy.const_mul _)
      have hvol_α : volume.real (subcube n α) = c⁻¹ := by
        rw [measureReal_def, hc_vol α]
      have h3 : IntegrableOn (fun _ : Eucl 5 => m ^ 2) (subcube n α) volume :=
        integrableOn_const (hs := (hcube_fin α).ne)
      have h2m : IntegrableOn (fun y => 2 * m * (g y - g x)) (subcube n α) volume :=
        hgy.const_mul (2 * m)
      have heq_int : ∫ y in subcube n α, ((g y - g x) - m) ^ 2 =
          (∫ y in subcube n α, (g y - g x) ^ 2) - 2 * m * (∫ y in subcube n α, (g y - g x)) +
            c⁻¹ * m ^ 2 := by
        have hs1 : ∫ y in subcube n α, ((g y - g x) ^ 2 - 2 * m * (g y - g x)) + m ^ 2 =
            (∫ y in subcube n α, ((g y - g x) ^ 2 - 2 * m * (g y - g x))) +
              ∫ _ in subcube n α, m ^ 2 := integral_add h12 h3
        have hs2 : ∫ y in subcube n α, ((g y - g x) ^ 2 - 2 * m * (g y - g x)) =
            (∫ y in subcube n α, (g y - g x) ^ 2) - ∫ y in subcube n α, 2 * m * (g y - g x) :=
          integral_sub hgy2 h2m
        rw [hexp, hs1, hs2, integral_const_mul, setIntegral_const, hvol_α, smul_eq_mul]
      rw [heq_int] at hnn
      have hmul := mul_nonneg hc_pos.le hnn
      have hsimp : c * ((∫ y in subcube n α, (g y - g x) ^ 2) -
          2 * m * (∫ y in subcube n α, (g y - g x)) + c⁻¹ * m ^ 2) =
          c * (∫ y in subcube n α, (g y - g x) ^ 2) - m ^ 2 := by
        have : c * ∫ y in subcube n α, (g y - g x) = m := rfl
        have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
        calc c * ((∫ y in subcube n α, (g y - g x) ^ 2) -
              2 * m * (∫ y in subcube n α, (g y - g x)) + c⁻¹ * m ^ 2)
            = c * (∫ y in subcube n α, (g y - g x) ^ 2) -
              2 * m * (c * ∫ y in subcube n α, (g y - g x)) + (c * c⁻¹) * m ^ 2 := by ring
          _ = c * (∫ y in subcube n α, (g y - g x) ^ 2) - m ^ 2 := by rw [this, hci]; ring
      rw [hsimp, hm_eq] at hmul
      linarith
    have hshift : ∀ x ∈ subcube n α,
        ∫ y in subcube n α, (g y - g x) ^ 2 ≤ ∫ h in box, (g (x + h) - g x) ^ 2 := by
      intro x hx
      have hsub : (fun h => x + h) ⁻¹' subcube n α ⊆ box := fun h hh i => by
        have h1 := hx i; have h2 := hh i
        change -1 + 2 * (α i : ℝ) / n ≤ x i + h i ∧ x i + h i < -1 + 2 * ((α i : ℝ) + 1) / n at h2
        rw [abs_le]
        constructor <;> (field_simp at h1 h2 ⊢; linarith)
      have hmp := measurePreserving_add_left volume x
      have heq : ∫ y in subcube n α, (g y - g x) ^ 2 =
          ∫ h in (fun h => x + h) ⁻¹' subcube n α, (g (x + h) - g x) ^ 2 := by
        exact ((hmp.restrict_preimage (subcube_meas n α)).integral_comp
          (measurableEmbedding_addLeft x) (fun y => (g y - g x) ^ 2)).symm
      rw [heq]
      have hbox_int : IntegrableOn (fun h => (g (x + h) - g x) ^ 2) box volume := by
        let _ : IsFiniteMeasure (volume.restrict box) := ⟨by simpa using hbox_fin⟩
        exact (((hg_mem.comp_measurePreserving hmp).restrict box).sub
          (memLp_const (g x))).integrable_sq
      exact setIntegral_mono_set hbox_int (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
    have hlhs_int : IntegrableOn (fun x => (g x - avg α) ^ 2) (subcube n α) volume := by
      let _ : IsFiniteMeasure (volume.restrict (subcube n α)) := ⟨by simpa using hcube_fin α⟩
      exact ((hg_mem.restrict (subcube n α)).sub (memLp_const (avg α))).integrable_sq
    have hprod_int : Integrable (fun p : Eucl 5 × Eucl 5 => (g (p.1 + p.2) - g p.1) ^ 2)
        (volume.prod (volume.restrict box)) := by
      let _ : IsFiniteMeasure (volume.restrict box) := ⟨by simpa using hbox_fin⟩
      have hmeas : AEStronglyMeasurable
          (fun p : Eucl 5 × Eucl 5 => (g (p.1 + p.2) - g p.1) ^ 2)
          (volume.prod (volume.restrict box)) := by
        have hm1 : AEStronglyMeasurable (fun p : Eucl 5 × Eucl 5 => g (p.1 + p.2))
            (volume.prod volume) :=
          hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_add_prod (volume : Measure (Eucl 5))
              (volume : Measure (Eucl 5))).quasiMeasurePreserving)
        have hm2 : AEStronglyMeasurable (fun p : Eucl 5 × Eucl 5 => g p.1)
            (volume.prod volume) :=
          hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        exact ((hm1.sub hm2).pow 2).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
      rw [integrable_prod_iff' hmeas]
      refine ⟨ae_of_all _ fun h => ?_, ?_⟩
      · exact ((hg_mem.comp_measurePreserving
          (measurePreserving_add_right volume h)).sub hg_mem).integrable_sq
      · refine Integrable.mono' (integrable_const (4 * ‖valCLM a‖ ^ 2))
          hmeas.prod_swap.norm.integral_prod_right' (ae_of_all _ fun h => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
        have hsn : ∫ x : Eucl 5, ‖(g (x + h) - g x) ^ 2‖ =
            ∫ x : Eucl 5, (g (x + h) - g x) ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sq_nonneg _))
        rw [hsn]
        have hg_sq : ∫ x : Eucl 5, (g x) ^ 2 = ‖valCLM a‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have : (fun x => (g x) ^ 2) = ball5.indicator (fun x => ((valCLM a : Eucl 5 →
            ℝ) x) ^ 2) := by
            ext x; by_cases hx : x ∈ ball5 <;> simp [g, hx, sq]
          rw [this, integral_indicator ball5_meas]
          exact (integral_congr_ae (ae_of_all _ fun _ => by simp [sq])).symm
        have hgh_sq : ∫ x : Eucl 5, (g (x + h)) ^ 2 = ‖valCLM a‖ ^ 2 := by
          rw [integral_add_right_eq_self (fun x => (g x) ^ 2) h, hg_sq]
        have hle2 : ∀ x, (g (x + h) - g x) ^ 2 ≤ 2 * (g (x + h)) ^ 2 + 2 * (g x) ^ 2 :=
          fun x => by nlinarith [sq_nonneg (g (x + h) + g x)]
        have hi_sh := (hg_mem.comp_measurePreserving
          (measurePreserving_add_right volume h)).integrable_sq
        calc ∫ x, (g (x + h) - g x) ^ 2
            ≤ ∫ x, (2 * (g (x + h)) ^ 2 + 2 * (g x) ^ 2) :=
              integral_mono ((hg_mem.comp_measurePreserving
                (measurePreserving_add_right volume h)).sub hg_mem).integrable_sq
                ((hi_sh.const_mul 2).add (hg_mem.integrable_sq.const_mul 2)) hle2
          _ = 4 * ‖valCLM a‖ ^ 2 := by
              have h2a : Integrable (fun x => 2 * (g (x + h)) ^ 2) volume := hi_sh.const_mul 2
              have h2b : Integrable (fun x => 2 * (g x) ^ 2) volume :=
                hg_mem.integrable_sq.const_mul 2
              rw [integral_add h2a h2b,
                integral_const_mul, integral_const_mul, hgh_sq, hg_sq]; ring
    have hrhs_int : IntegrableOn (fun x => c * ∫ h in box, (g (x + h) - g x) ^ 2)
        (subcube n α) volume :=
      (hprod_int.integral_prod_left.const_mul c).restrict
    rw [← integral_const_mul]
    exact setIntegral_mono_on hlhs_int hrhs_int (subcube_meas n α)
      fun x hx => (hpt x hx).trans (mul_le_mul_of_nonneg_left (hshift x hx) hc_pos.le)
  have hprod_all : Integrable (fun p : Eucl 5 × Eucl 5 => (g (p.1 + p.2) - g p.1) ^ 2)
      (volume.prod (volume.restrict box)) := by
    let _ : IsFiniteMeasure (volume.restrict box) := ⟨by simpa using hbox_fin⟩
    have hmeas : AEStronglyMeasurable
        (fun p : Eucl 5 × Eucl 5 => (g (p.1 + p.2) - g p.1) ^ 2)
        (volume.prod (volume.restrict box)) :=
      (((hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_add_prod (volume : Measure (Eucl 5))
            (volume : Measure (Eucl 5))).quasiMeasurePreserving)).sub
        (hg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).pow 2).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun h => ((hg_mem.comp_measurePreserving
      (measurePreserving_add_right volume h)).sub hg_mem).integrable_sq, ?_⟩
    refine Integrable.mono' (integrable_const ((20 / (n : ℝ) ^ 2) * ‖a‖ ^ 2))
      hmeas.prod_swap.norm.integral_prod_right' ((ae_restrict_iff' hbox_meas).mpr (ae_of_all _ fun
        h hh => ?_))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity),
      show (∫ x, ‖(g (x + h) - g x) ^ 2‖) = ∫ x, (g (x + h) - g x) ^ 2 from
        integral_congr_ae (ae_of_all _ fun _ => Real.norm_of_nonneg (sq_nonneg _))]
    refine (h01Sub_translate_sq_le a h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖a‖))
    rw [norm_sq_eucl]
    calc ∑ i : Fin 5, h i ^ 2 ≤ ∑ _ : Fin 5, (2 / (n : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [hh i, abs_nonneg (h i)]) (hh i)
      _ = 20 / (n : ℝ) ^ 2 := by simp; ring
  let qFn : Eucl 5 → ℝ := fun x =>
    ∑ α : Fin 5 → Fin n, avg α * (subcube n α).indicator (1 : Eucl 5 → ℝ) x
  simp_rw [← havg_eq]
  have hpointwise : ∀ x ∈ ball5,
      ((valCLM a : Eucl 5 → ℝ) x - qFn x) ^ 2 =
        ∑ α : Fin 5 → Fin n, (subcube n α).indicator (fun y => (g y - avg α) ^ 2) x := by
    intro x hx
    obtain ⟨α0, hα0⟩ := mem_iUnion.mp (ball5_subset_subcubes hn hx)
    have hother : ∀ α, α ≠ α0 → x ∉ subcube n α :=
      fun α hne hm => Set.disjoint_left.mp (subcube_disjoint n hne) hm hα0
    have hq : qFn x = avg α0 := by
      change ∑ α : Fin 5 → Fin n, avg α * (subcube n α).indicator 1 x = avg α0
      rw [Finset.sum_eq_single α0 (fun α _ hne => by simp [hother α hne]) (by simp)]
      simp [hα0]
    have hr : ∑ α : Fin 5 → Fin n, (subcube n α).indicator (fun y => (g y - avg α) ^ 2) x =
        (g x - avg α0) ^ 2 := by
      rw [Finset.sum_eq_single α0 (fun α _ hne =>
        indicator_of_notMem (hother α hne) _) (by simp)]
      simp [hα0]
    rw [hq, hr]; simp [g, hx]
  calc ∫ x in ball5, ((valCLM a : Eucl 5 → ℝ) x - qFn x) ^ 2
      = ∫ x in ball5, ∑ α : Fin 5 → Fin n,
          (subcube n α).indicator (fun y => (g y - avg α) ^ 2) x :=
        setIntegral_congr_fun ball5_meas hpointwise
    _ ≤ ∑ α : Fin 5 → Fin n, ∫ x in subcube n α, (g x - avg α) ^ 2 := by
        have hi : ∀ α ∈ (Finset.univ : Finset (Fin 5 → Fin n)),
            Integrable ((subcube n α).indicator (fun y => (g y - avg α) ^ 2)) volume := by
          intro α _
          rw [integrable_indicator_iff (subcube_meas n α)]
          let _ : IsFiniteMeasure (volume.restrict (subcube n α)) := ⟨by simpa using hcube_fin α⟩
          exact ((hg_mem.restrict (subcube n α)).sub (memLp_const (avg α))).integrable_sq
        rw [integral_finsetSum _ (fun α hα => (hi α hα).restrict)]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [← integral_indicator (subcube_meas n α)]
        exact setIntegral_le_integral (hi α (Finset.mem_univ α))
          (ae_of_all _ fun x => by by_cases hx : x ∈ subcube n α <;> simp [hx, sq_nonneg])
    _ ≤ c * ∫ x : Eucl 5, ∫ h in box, (g (x + h) - g x) ^ 2 := by
        refine (Finset.sum_le_sum fun α _ => hα_bound α).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        let F : Eucl 5 → ℝ := fun x => ∫ h in box, (g (x + h) - g x) ^ 2
        have hFi : Integrable F volume := hprod_all.integral_prod_left
        have hFnn : ∀ x, 0 ≤ F x := fun x => setIntegral_nonneg hbox_meas fun _ _ => sq_nonneg _
        have hsum_ind : ∑ α : Fin 5 → Fin n, ∫ x in subcube n α, F x =
            ∫ x : Eucl 5, ∑ α : Fin 5 → Fin n, (subcube n α).indicator F x := by
          rw [integral_finsetSum _ fun α _ => hFi.indicator (subcube_meas n α)]
          exact Finset.sum_congr rfl fun α _ => (integral_indicator (subcube_meas n α)).symm
        rw [hsum_ind]
        refine integral_mono (integrable_finsetSum _ fun α _ => hFi.indicator (subcube_meas n α))
          hFi fun x => ?_
        by_cases hex : ∃ α, x ∈ subcube n α
        · obtain ⟨α0, hα0⟩ := hex
          have hs : ∑ α : Fin 5 → Fin n, (subcube n α).indicator F x = F x := by
            rw [Finset.sum_eq_single α0 (fun α _ hne =>
              indicator_of_notMem (fun hm =>
                Set.disjoint_left.mp (subcube_disjoint n hne) hm hα0) F) (by simp)]
            exact indicator_of_mem hα0 F
          exact hs.le
        · have h0 : ∑ α : Fin 5 → Fin n, (subcube n α).indicator F x = 0 :=
            Finset.sum_eq_zero fun α _ => indicator_of_notMem (fun hm => hex ⟨α, hm⟩) F
          rw [h0]
          exact hFnn x
    _ = c * ∫ h in box, ∫ x : Eucl 5, (g (x + h) - g x) ^ 2 := by
        rw [integral_integral_swap hprod_all]
    _ ≤ c * ∫ _ in box, ((20 / (n : ℝ) ^ 2) * ‖a‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        refine setIntegral_mono_on hprod_all.integral_prod_right
          (integrableOn_const (hs := hbox_fin.ne)) hbox_meas fun h hh => ?_
        refine (h01Sub_translate_sq_le a h).trans
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖a‖))
        rw [norm_sq_eucl]
        calc ∑ i : Fin 5, h i ^ 2 ≤ ∑ _ : Fin 5, (2 / (n : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [hh i, abs_nonneg (h i)]) (hh i)
          _ = 20 / (n : ℝ) ^ 2 := by simp; ring
    _ = (640 / (n : ℝ) ^ 2) * ‖a‖ ^ 2 := by
        rw [setIntegral_const, show volume.real box = (4 / (n : ℝ)) ^ 5 by
          rw [measureReal_def, hbox_vol], smul_eq_mul]
        simp only [c]
        have hne : (n : ℝ) ≠ 0 := hnp.ne'
        field_simp
        ring

private theorem dirichletT_compact : IsCompactOperator dirichletT := by
  let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
  let indLp : ∀ (n : ℕ) (α : Fin 5 → Fin n), L2B := fun n α =>
    ((memLp_const (1 : ℝ)).indicator (subcube_meas n α)).toLp
      ((subcube n α).indicator (1 : Eucl 5 → ℝ))
  let ℓ : ∀ (n : ℕ) (α : Fin 5 → Fin n), L2B →L[ℝ] ℝ := fun n α =>
    (((n : ℝ) / 2) ^ 5) • ((innerSL ℝ (indLp n α)).comp dirichletT)
  let Q : ℕ → L2B →L[ℝ] L2B := fun n =>
    ∑ α : Fin 5 → Fin (n + 1), (ℓ (n + 1) α).smulRight (indLp (n + 1) α)
  have hQc : ∀ n, IsCompactOperator (Q n) := fun n =>
    finite_rank_isCompact Finset.univ (ℓ (n + 1)) (indLp (n + 1))
  have hQt : Tendsto Q atTop (nhds dirichletT) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (60 : ℝ) / ((n : ℝ) + 1))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 60 / ((n : ℝ) + 1))
        fun f => ?_
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have hℓ_eq : ∀ α : Fin 5 → Fin (n + 1), ℓ (n + 1) α f =
          (((n + 1 : ℕ) : ℝ) / 2) ^ 5 *
            ∫ y in ball5 ∩ subcube (n + 1) α, (valCLM (resH01 f) : Eucl 5 → ℝ) y := by
        intro α
        simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, dirichletT, Nat.cast_succ]
        congr 1
        rw [L2.inner_def]
        have hc : ∫ y, inner ℝ ((indLp (n + 1) α : Eucl 5 → ℝ) y)
            ((valCLM (resH01 f) : Eucl 5 → ℝ) y) ∂muB =
            ∫ y in ball5, (subcube (n + 1) α).indicator
              (valCLM (resH01 f) : Eucl 5 → ℝ) y := by
          refine integral_congr_ae ?_
          filter_upwards [((memLp_const (1 : ℝ)).indicator (subcube_meas (n + 1) α)).coeFn_toLp]
            with y hy
          change ((valCLM (resH01 f) : Eucl 5 → ℝ) y) * ((indLp (n + 1) α : Eucl 5 → ℝ) y) = _
          rw [show (indLp (n + 1) α : Eucl 5 → ℝ) y = (subcube (n + 1) α).indicator 1 y from hy]
          by_cases hys : y ∈ subcube (n + 1) α <;> simp [hys]
        rw [hc, integral_indicator (subcube_meas (n + 1) α),
          Measure.restrict_restrict (subcube_meas (n + 1) α), inter_comm]
      have hsq : ‖(Q n - dirichletT) f‖ ^ 2 ≤ (60 / ((n : ℝ) + 1) * ‖f‖) ^ 2 := by
        rw [sub_apply, norm_sub_rev, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcoe : ((dirichletT f - Q n f : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
            fun x => (valCLM (resH01 f) : Eucl 5 → ℝ) x -
              ∑ α : Fin 5 → Fin (n + 1), ℓ (n + 1) α f *
                (subcube (n + 1) α).indicator (1 : Eucl 5 → ℝ) x := by
          have hsum_coe : ((Q n f : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
              fun x => ∑ α : Fin 5 → Fin (n + 1), ℓ (n + 1) α f *
                (subcube (n + 1) α).indicator (1 : Eucl 5 → ℝ) x := by
            have h1 : Q n f = ∑ α : Fin 5 → Fin (n + 1), ℓ (n + 1) α f • indLp (n + 1) α := by
              simp [Q]
            rw [h1]
            have h2 := Lp.coeFn_finsetSum Finset.univ (fun α : Fin 5 → Fin (n + 1) =>
              ℓ (n + 1) α f • indLp (n + 1) α)
            have h3 : ∀ α : Fin 5 → Fin (n + 1),
                ((ℓ (n + 1) α f • indLp (n + 1) α : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
                  fun x => ℓ (n + 1) α f * (subcube (n + 1) α).indicator 1 x := fun α => by
              filter_upwards [Lp.coeFn_smul (ℓ (n + 1) α f) (indLp (n + 1) α),
                ((memLp_const (1 : ℝ)).indicator (subcube_meas (n + 1) α)).coeFn_toLp]
                with x ha hb
              rw [ha, Pi.smul_apply, show (indLp (n + 1) α : Eucl 5 → ℝ) x =
                (subcube (n + 1) α).indicator 1 x from hb, smul_eq_mul]
            let _ : Finite (Fin 5 → Fin (n + 1)) := inferInstance
            filter_upwards [h2, eventually_all.mpr h3] with x hx hα
            rw [hx]
            simp only [Finset.sum_apply]
            exact Finset.sum_congr rfl fun α _ => hα α
          filter_upwards [Lp.coeFn_sub (dirichletT f) (Q n f), hsum_coe] with x hx hs
          rw [hx, Pi.sub_apply, hs]; rfl
        have hint_eq : ∫ x, inner ℝ (((dirichletT f - Q n f : L2B) : Eucl 5 → ℝ) x)
            (((dirichletT f - Q n f : L2B) : Eucl 5 → ℝ) x) ∂muB =
            ∫ x in ball5, ((valCLM (resH01 f) : Eucl 5 → ℝ) x -
              ∑ α : Fin 5 → Fin (n + 1),
                ((((n + 1 : ℕ) : ℝ) / 2) ^ 5 *
                  ∫ y in ball5 ∩ subcube (n + 1) α, (valCLM (resH01 f) : Eucl 5 → ℝ) y) *
                  (subcube (n + 1) α).indicator 1 x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with x hx
          change (((dirichletT f - Q n f : L2B) : Eucl 5 → ℝ) x) *
            (((dirichletT f - Q n f : L2B) : Eucl 5 → ℝ) x) = _
          rw [hx, ← sq]
          congr 2; congr 1; ext α; rw [hℓ_eq α]
        rw [hint_eq]
        refine (subcube_avg_err hpos (resH01 f)).trans ?_
        have hrn : ‖resH01 f‖ ^ 2 ≤ 4 * ‖f‖ ^ 2 := by
          have := resH01_norm_le f
          nlinarith [norm_nonneg (resH01 f), norm_nonneg f]
        have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
        rw [hn1]
        calc (640 / ((n : ℝ) + 1) ^ 2) * ‖resH01 f‖ ^ 2
            ≤ (640 / ((n : ℝ) + 1) ^ 2) * (4 * ‖f‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hrn (by positivity)
          _ = (2560 / ((n : ℝ) + 1) ^ 2) * ‖f‖ ^ 2 := by ring
          _ ≤ (3600 / ((n : ℝ) + 1) ^ 2) * ‖f‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg ‖f‖)
          _ = (60 / ((n : ℝ) + 1) * ‖f‖) ^ 2 := by field_simp; ring
      exact le_of_sq_le_sq hsq (by positivity)
    · exact (tendsto_const_nhds (x := (60 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  exact isCompactOperator_of_tendsto hQt (Eventually.of_forall hQc)

private theorem not_finiteDimensional_L2B : ¬ FiniteDimensional ℝ L2B := by
  let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
  let sh : ℕ → Set (Eucl 5) := fun k =>
    Metric.ball 0 (1 / ((k : ℝ) + 1)) \ Metric.closedBall 0 (1 / ((k : ℝ) + 2))
  have hsh_meas : ∀ k, MeasurableSet (sh k) :=
    fun _ => measurableSet_ball.diff measurableSet_closedBall
  have hsh_sub : ∀ k, sh k ⊆ ball5 := fun k x hx => by
    have hlt : ‖x‖ < 1 / ((k : ℝ) + 1) := by simpa using hx.1
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity)
    simpa [ball5] using hlt.trans_le hle
  have hsh_pos : ∀ k, 0 < (volume (sh k)).toReal := fun k => by
    have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hvol : volume (sh k) =
        ENNReal.ofReal (volB * ((1 / ((k : ℝ) + 1)) ^ 5 - (1 / ((k : ℝ) + 2)) ^ 5)) := by
      have hcfin : volume (Metric.closedBall (0 : Eucl 5) (1 / ((k : ℝ) + 2))) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      rw [measure_sdiff (Metric.closedBall_subset_ball hlt)
        measurableSet_closedBall.nullMeasurableSet hcfin,
        volume_ball5_radius _ (by positivity), volume_closedBall5_radius _ (by positivity),
        ← ENNReal.ofReal_sub _ (mul_nonneg volB_pos.le (by positivity)), mul_sub]
    rw [hvol, ENNReal.toReal_ofReal]
    · exact mul_pos volB_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt (by positivity) (by norm_num)))
    · exact mul_nonneg volB_pos.le
        (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hlt.le 5))
  let v : ℕ → L2B := fun k =>
    (Real.sqrt (volume (sh k)).toReal)⁻¹ •
      ((memLp_const (1 : ℝ)).indicator (hsh_meas k)).toLp ((sh k).indicator 1)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    have hprod : @inner ℝ L2B _
        (((memLp_const (1 : ℝ)).indicator (hsh_meas j)).toLp ((sh j).indicator 1))
        (((memLp_const (1 : ℝ)).indicator (hsh_meas k)).toLp ((sh k).indicator 1)) =
        if j = k then (volume (sh j)).toReal else 0 := by
      rw [l2b_inner]
      by_cases hjk : j = k
      · subst hjk
        simp only [if_true]
        have heq : (fun x : Eucl 5 => (sh j).indicator (1 : Eucl 5 → ℝ) x *
            (sh j).indicator (1 : Eucl 5 → ℝ) x) = (sh j).indicator 1 := by
          ext x; by_cases hx : x ∈ sh j <;> simp [hx]
        have hmv : muB.real (sh j) = (volume (sh j)).toReal := by
          rw [measureReal_def, muB, Measure.restrict_apply (hsh_meas j),
            inter_eq_self_of_subset_left (hsh_sub j)]
        rw [heq, integral_indicator (hsh_meas j)]
        change ∫ _ in sh j, (1 : ℝ) ∂muB = _
        rw [setIntegral_const, hmv, smul_eq_mul, mul_one]
      · simp only [hjk, if_false]
        have hdisj : ∀ x : Eucl 5, ¬(x ∈ sh j ∧ x ∈ sh k) := by
          rintro x ⟨hjx, hkx⟩
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have hle : (j : ℝ) + 2 ≤ (k : ℝ) + 1 := by
              have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith
            have h1 : ‖x‖ < 1 / ((k : ℝ) + 1) := by simpa using hkx.1
            have h2 : 1 / ((j : ℝ) + 2) < ‖x‖ := by simpa using hjx.2
            have h3 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity) hle
            linarith
          · have hle : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by
              have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith
            have h1 : ‖x‖ < 1 / ((j : ℝ) + 1) := by simpa using hjx.1
            have h2 : 1 / ((k : ℝ) + 2) < ‖x‖ := by simpa using hkx.2
            have h3 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2) :=
              one_div_le_one_div_of_le (by positivity) hle
            linarith
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
        by_cases hx : x ∈ sh j
        · have hnk : x ∉ sh k := fun hk => hdisj x ⟨hx, hk⟩
          simp [hx, hnk]
        · simp [hx]
    simp only [v, real_inner_smul_left, real_inner_smul_right, hprod]
    by_cases hjk : j = k
    · subst hjk
      have hp := hsh_pos j
      have hsq : Real.sqrt (volume (sh j)).toReal * Real.sqrt (volume (sh j)).toReal =
          (volume (sh j)).toReal := Real.mul_self_sqrt hp.le
      simp only [if_true]
      have hne : Real.sqrt (volume (sh j)).toReal ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp
      linarith
    · simp [hjk]
  intro hfd
  let _ : Finite ℕ := Module.Finite.finite_basis (Module.Basis.span horth.linearIndependent)
  exact not_finite ℕ

private theorem eigensystem_of_principal_simple
    (hsimple : ∀ (ν : ℕ → ℝ) (e : ℕ → L2B),
      (∀ k, 0 < ν k) → Antitone ν → Tendsto ν atTop (nhds 0) →
      (∀ k, dirichletT (e k) = ν k • e k) → Orthonormal ℝ e →
      (∀ f : L2B, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ L2B _ f (e k) • e k)
        atTop (nhds f)) →
      ∃ x : L2B, x ≠ 0 ∧ ∀ y : L2B, dirichletT y = ν 0 • y → ∃ c : ℝ, y = c • x) :
    ∃ (ν : ℕ → ℝ) (e : ℕ → L2B),
      (∀ k, 0 < ν k) ∧
      Antitone ν ∧
      Tendsto ν atTop (nhds 0) ∧
      (∀ k, dirichletT (e k) = ν k • e k) ∧
      Orthonormal ℝ e ∧
      (∀ f : L2B, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ L2B _ f (e k) • e k)
        atTop (nhds f)) ∧
      IsDirichletLaplacianEigensystem ball5 (fun k => -(ν k)⁻¹)
        (fun k x => (e k : Eucl 5 → ℝ) x) := by
  obtain ⟨ν, e, hν_pos, hν_anti, hν_tend, he_eig, he_orth, he_comp, he_simp⟩ :=
    compact_pos_spectral not_finiteDimensional_L2B dirichletT dirichletT_compact
      dirichletT_symm dirichletT_pos
  obtain ⟨x0, hx0, h1d⟩ := hsimple ν e hν_pos hν_anti hν_tend he_eig he_orth he_comp
  have hν10 : ν 1 < ν 0 := he_simp x0 hx0 h1d
  let lam : ℕ → ℝ := fun k => -(ν k)⁻¹
  let w : ℕ → Eucl 5 → ℝ := fun k => (e k : Eucl 5 → ℝ)
  let aE : ℕ → H01Sub := fun k => (ν k)⁻¹ • resH01 (e k)
  have haE_val : ∀ k, valCLM (aE k) = e k := fun k => by
    simp only [aE, map_smul]
    change (ν k)⁻¹ • dirichletT (e k) = e k
    rw [he_eig k, smul_smul, inv_mul_cancel₀ (hν_pos k).ne', one_smul]
  have haE_inner : ∀ k (b : H01Sub),
      @inner ℝ H01Sub _ (aE k) b = (-lam k) * @inner ℝ L2B _ (e k) (valCLM b) := fun k b => by
    have h1 : @inner ℝ H01Sub _ (aE k) b = (ν k)⁻¹ * @inner ℝ H01Sub _ (resH01 (e k)) b :=
      real_inner_smul_left (resH01 (e k)) b (ν k)⁻¹
    rw [h1, resH01_inner]; simp [lam]
  let dw : ℕ → Fin 5 → Eucl 5 → ℝ := fun k i => (((aE k).1 i : L2B) : Eucl 5 → ℝ)
  have hw_h01 : ∀ k, IsH01WithGrad ball5 (w k) (dw k) := fun k => by
    have h := h01Sub_isH01 (aE k)
    rw [haE_val k] at h
    exact h
  have hlam0 : lam 0 < 0 := neg_neg_of_pos (inv_pos.mpr (hν_pos 0))
  have hlam10 : lam 1 < lam 0 :=
    neg_lt_neg (inv_strictAnti₀ (hν_pos 1) hν10)
  have hlam_anti : Antitone lam := fun j k hjk => by
    rcases eq_or_lt_of_le (hν_anti hjk) with heq | hlt
    · simp [lam, heq]
    · exact (neg_lt_neg (inv_strictAnti₀ (hν_pos k) hlt)).le
  have hweak : ∀ (k : ℕ) (φ : Eucl 5 → ℝ) (g : Fin 5 → Eucl 5 → ℝ),
      IsH01WithGrad ball5 φ g →
      (∑ i : Fin 5, ∫ x in ball5, dw k i x * g i x) = (-lam k) * ∫ x in ball5, w k x * φ x := by
    intro k φ g hφ
    obtain ⟨b, hbv, hbg⟩ := isH01_to_H01Sub hφ
    have hlhs : @inner ℝ H01Sub _ (aE k) b = ∑ i : Fin 5, ∫ x in ball5, dw k i x * g i x := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgm : MemLp (g i) 2 muB := hφ.2.1 i
      have hbgi : b.1 i = hgm.toLp (g i) := hbg i
      rw [hbgi, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgm.coeFn_toLp] with x hx
      change ((hgm.toLp (g i) : Eucl 5 → ℝ) x) * (dw k i x) = _
      rw [hx, mul_comm]
    have hrhs : @inner ℝ L2B _ (e k) (valCLM b) = ∫ x in ball5, w k x * φ x := by
      have hφm : MemLp φ 2 muB := hφ.1
      have hbv' : valCLM b = hφm.toLp φ := hbv
      rw [hbv', L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφm.coeFn_toLp] with x hx
      change ((hφm.toLp φ : Eucl 5 → ℝ) x) * (w k x) = _
      rw [hx, mul_comm]
    rw [← hlhs, ← hrhs, haE_inner]
  have horth_int : ∀ j k : ℕ, ∫ x in ball5, w j x * w k x = if j = k then 1 else 0 := by
    intro j k
    have h := orthonormal_iff_ite.mp he_orth j k
    rw [← h, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [w, mul_comm])
  have hL2_comp : ∀ u : Eucl 5 → ℝ, MemLp u 2 muB →
      Tendsto (fun n => eLpNorm (fun x => spectralProj ball5 w n u x - u x) 2 muB)
        atTop (nhds 0) := by
    intro u hu
    have hsp_mem : ∀ n, MemLp (spectralProj ball5 w n u) 2 muB := fun n =>
      memLp_finsetSum (Finset.range n) fun k _ => (Lp.memLp (e k)).const_mul _
    rw [eLpNorm_tendsto_iff_toLp hsp_mem hu]
    have hsp_lp : ∀ n, (hsp_mem n).toLp (spectralProj ball5 w n u) =
        ∑ k ∈ Finset.range n, @inner ℝ L2B _ (hu.toLp u) (e k) • e k := fun n => by
      refine Lp.ext_iff.mpr ?_
      have hsum := Lp.coeFn_finsetSum (Finset.range n) (fun k =>
        @inner ℝ L2B _ (hu.toLp u) (e k) • e k)
      have hsm : ∀ k, ((@inner ℝ L2B _ (hu.toLp u) (e k) • e k : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
          fun x => (∫ y in ball5, u y * w k y) * w k x := fun k => by
        have hc : @inner ℝ L2B _ (hu.toLp u) (e k) = ∫ y in ball5, u y * w k y := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hu.coeFn_toLp] with y hy
          change (w k y) * ((hu.toLp u : Eucl 5 → ℝ) y) = _
          rw [hy, mul_comm]
        filter_upwards [Lp.coeFn_smul (@inner ℝ L2B _ (hu.toLp u) (e k)) (e k)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, hc]
      filter_upwards [(hsp_mem n).coeFn_toLp, hsum, eventually_all.mpr
        (fun k : Fin n => hsm k.1)] with x h1 h2 h3
      rw [h1, h2, Finset.sum_apply, spectralProj]
      refine Finset.sum_congr rfl fun k hk => (h3 ⟨k, Finset.mem_range.mp hk⟩).symm
    simp_rw [hsp_lp]
    exact he_comp (hu.toLp u)
  have hH1_orth : ∀ j k : ℕ, j ≠ k →
      (∑ i : Fin 5, ∫ x in ball5, dw j i x * dw k i x) = 0 := fun j k hjk => by
    rw [hweak j (w k) (dw k) (hw_h01 k), horth_int j k, if_neg hjk, mul_zero]
  have hH1_comp : ∀ (u : Eucl 5 → ℝ) (g : Fin 5 → Eucl 5 → ℝ), IsH01WithGrad ball5 u g →
      ∀ i : Fin 5, Tendsto (fun n => eLpNorm
        (fun x => (∑ k ∈ Finset.range n, (∫ y in ball5, u y * w k y) * dw k i x) - g i x)
        2 muB) atTop (nhds 0) := by
    intro u g hug i
    obtain ⟨b, hbv, hbg⟩ := isH01_to_H01Sub hug
    let fE : ℕ → H01Sub := fun k => (Real.sqrt (ν k)) • aE k
    have hfE_orth : Orthonormal ℝ fE := by
      rw [orthonormal_iff_ite]
      intro j k
      change @inner ℝ H01Sub _ (Real.sqrt (ν j) • aE j) (Real.sqrt (ν k) • aE k) = _
      rw [real_inner_smul_left (aE j) _ _, real_inner_smul_right (aE j) (aE k) _,
        haE_inner, haE_val, orthonormal_iff_ite.mp he_orth j k]
      simp only [lam, neg_neg]
      by_cases hjk : j = k
      · subst hjk
        have hp := hν_pos j
        simp only [if_true, mul_one]
        calc Real.sqrt (ν j) * (Real.sqrt (ν j) * (ν j)⁻¹)
            = (Real.sqrt (ν j) * Real.sqrt (ν j)) * (ν j)⁻¹ := by ring
          _ = 1 := by rw [Real.mul_self_sqrt hp.le, mul_inv_cancel₀ hp.ne']
      · simp [hjk]
    have hfE_dense : ∀ z : H01Sub, (∀ k, @inner ℝ H01Sub _ z (fE k) = 0) → z = 0 := by
      intro z hz
      have hv0 : valCLM z = 0 := by
        have hzk : ∀ k, @inner ℝ L2B _ (valCLM z) (e k) = 0 := fun k => by
          have h := hz k
          rw [real_inner_comm] at h
          change @inner ℝ H01Sub _ (Real.sqrt (ν k) • aE k) z = 0 at h
          rw [real_inner_smul_left (aE k) z _, haE_inner] at h
          simp only [lam, neg_neg] at h
          have hne : Real.sqrt (ν k) * (ν k)⁻¹ ≠ 0 :=
            mul_ne_zero (Real.sqrt_pos.mpr (hν_pos k)).ne' (inv_ne_zero (hν_pos k).ne')
          have h' : (Real.sqrt (ν k) * (ν k)⁻¹) * @inner ℝ L2B _ (e k) (valCLM z) = 0 := by
            linarith
          have h0 := (mul_eq_zero.mp h').resolve_left hne
          rwa [real_inner_comm]
        have ht := he_comp (valCLM z)
        simp_rw [hzk, zero_smul, Finset.sum_const_zero] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      let _ : CompleteSpace H01Sub := isClosed_H01Sub.completeSpace_coe
      have hzr : ∀ r : Fin 5, z.1 r = 0 := fun r => by
        refine orthog_zero_ball5 (z.1 r) fun φ hφ => ?_
        have hibp := valCLM_ibp z r hφ
        have h0 : ∫ x in ball5, (valCLM z : Eucl 5 → ℝ) x * partialDeriv r φ x = 0 := by
          rw [hv0]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 muB] with x hx
          rw [hx, Pi.zero_apply, zero_mul]
        linarith
      exact Subtype.ext (by ext r : 1; exact hzr r)
    let _ : CompleteSpace H01Sub := isClosed_H01Sub.completeSpace_coe
    have hbt := orthonormal_tendsto_of_dense hfE_orth hfE_dense b
    have hterm : ∀ k, @inner ℝ H01Sub _ b (fE k) • fE k =
        (∫ y in ball5, u y * w k y) • aE k := fun k => by
      have hp := hν_pos k
      rw [real_inner_comm]
      have hi : @inner ℝ H01Sub _ (fE k) b =
          Real.sqrt (ν k) * ((ν k)⁻¹ * @inner ℝ L2B _ (e k) (valCLM b)) := by
        change @inner ℝ H01Sub _ (Real.sqrt (ν k) • aE k) b = _
        rw [real_inner_smul_left (aE k) b _, haE_inner]; simp only [lam, neg_neg]
      rw [hi]; change _ • (Real.sqrt (ν k) • aE k) = _; rw [smul_smul]
      congr 1
      have hc : @inner ℝ L2B _ (e k) (valCLM b) = ∫ y in ball5, u y * w k y := by
        have hum : MemLp u 2 muB := hug.1
        have hbv' : valCLM b = hum.toLp u := hbv
        rw [hbv', L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hum.coeFn_toLp] with y hy
        change ((hum.toLp u : Eucl 5 → ℝ) y) * (w k y) = _
        rw [hy]
      rw [hc]
      have hsq : Real.sqrt (ν k) * Real.sqrt (ν k) = ν k := Real.mul_self_sqrt hp.le
      calc Real.sqrt (ν k) * ((ν k)⁻¹ * ∫ y in ball5, u y * w k y) * Real.sqrt (ν k)
          = ((Real.sqrt (ν k) * Real.sqrt (ν k)) * (ν k)⁻¹) * ∫ y in ball5, u y * w k y := by ring
        _ = ∫ y in ball5, u y * w k y := by rw [hsq, mul_inv_cancel₀ hp.ne', one_mul]
    simp_rw [hterm] at hbt
    have hgi_t : Tendsto (fun n => ∑ k ∈ Finset.range n,
        (∫ y in ball5, u y * w k y) • (aE k).1 i) atTop (nhds (b.1 i)) := by
      have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 5 => L2B) i).continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hbt)
      refine h1.congr fun n => ?_
      simp only [Function.comp_def, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
    have hsm_mem : ∀ n, MemLp
        (fun x => ∑ k ∈ Finset.range n, (∫ y in ball5, u y * w k y) * dw k i x) 2 muB :=
      fun n => memLp_finsetSum (Finset.range n) fun k _ => (Lp.memLp ((aE k).1 i)).const_mul _
    have hgi_mem : MemLp (g i) 2 muB := hug.2.1 i
    rw [eLpNorm_tendsto_iff_toLp hsm_mem hgi_mem]
    have hbg_i : b.1 i = hgi_mem.toLp (g i) := hbg i
    rw [← hbg_i]
    refine hgi_t.congr fun n => Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_finsetSum (Finset.range n) (fun k => (∫ y in ball5, u y *
      w k y) • (aE k).1 i)
    have h2 : ∀ k : Fin n,
        (((∫ y in ball5, u y * w k.1 y) • (aE k.1).1 i : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
          fun x => (∫ y in ball5, u y * w k.1 y) * dw k.1 i x := fun k => by
      filter_upwards [Lp.coeFn_smul (∫ y in ball5, u y * w k.1 y) ((aE k.1).1 i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [(hsm_mem n).coeFn_toLp, h1, eventually_all.mpr h2] with x ha hb hc
    rw [ha, hb, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk => hc ⟨k, Finset.mem_range.mp hk⟩
  exact ⟨ν, e, hν_pos, hν_anti, hν_tend, he_eig, he_orth, he_comp,
    hlam0, hlam10, hlam_anti, dw, hw_h01, hweak, horth_int, hL2_comp, hH1_orth, hH1_comp⟩

private theorem dirichletT_eig_of_weak {μ : ℝ} (hμ : 0 < μ) {u : Eucl 5 → ℝ}
    {g : Fin 5 → Eucl 5 → ℝ} (hug : IsH01WithGrad ball5 u g)
    (hweak : ∀ φ : Eucl 5 → ℝ, IsTestFunction ball5 φ →
      (∑ i : Fin 5, ∫ x in ball5, g i x * partialDeriv i φ x) =
        μ ^ 2 * ∫ x in ball5, u x * φ x) :
    dirichletT (hug.1.toLp u) = (μ ^ 2)⁻¹ • hug.1.toLp u := by
  obtain ⟨a, hav, hag⟩ := isH01_to_H01Sub hug
  have hres : resH01 (hug.1.toLp u) = (μ ^ 2)⁻¹ • a := by
    have hdiff : ∀ (φ : Eucl 5 → ℝ) (hφ : IsTestFunction ball5 φ),
        @inner ℝ H01Sub _ (resH01 (hug.1.toLp u) - (μ ^ 2)⁻¹ • a)
          ⟨testGradLp φ hφ, testGradLp_mem_H01Sub hφ⟩ = 0 := by
      intro φ hφ
      rw [inner_sub_left, real_inner_smul_left a _ _, resH01_inner,
        show valCLM ⟨testGradLp φ hφ, testGradLp_mem_H01Sub hφ⟩ = testValLp φ hφ from
          valFn_test hφ]
      have hum : MemLp u 2 muB := hug.1
      have h1 : @inner ℝ L2B _ (hum.toLp u) (testValLp φ hφ) = ∫ x in ball5, u x * φ x :=
        l2b_inner hum (test_memLp hφ 2)
      have h2 : @inner ℝ H01Sub _ a ⟨testGradLp φ hφ, testGradLp_mem_H01Sub hφ⟩ =
          ∑ i : Fin 5, ∫ x in ball5, g i x * partialDeriv i φ x := by
        rw [Submodule.coe_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hgm : MemLp (g i) 2 muB := hug.2.1 i
        have hagi : a.1 i = hgm.toLp (g i) := hag i
        rw [hagi]; exact l2b_inner hgm (test_memLp (test_hasCompactSupport_partialDeriv i hφ) 2)
      rw [h1, h2, hweak φ hφ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hμ.ne'), one_mul,
        sub_self]
    let d : H01Sub := resH01 (hug.1.toLp u) - (μ ^ 2)⁻¹ • a
    obtain ⟨φs, hφs, ht⟩ := (mem_H01Sub_iff d.1).mp d.2
    have hlim : Tendsto (fun n => @inner ℝ H01Sub _ d
        ⟨testGradLp (φs n) (hφs n), testGradLp_mem_H01Sub (hφs n)⟩) atTop
        (nhds (@inner ℝ H01Sub _ d d)) :=
      tendsto_const_nhds.inner (tendsto_subtype_rng.mpr ht)
    have hlim' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds (@inner ℝ H01Sub _ d d)) :=
      hlim.congr fun n => hdiff (φs n) (hφs n)
    have hd0 : @inner ℝ H01Sub _ d d = 0 := tendsto_nhds_unique hlim' tendsto_const_nhds
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
  have hum : MemLp u 2 muB := hug.1
  change valCLM (resH01 (hum.toLp u)) = (μ ^ 2)⁻¹ • hum.toLp u
  have hres' : resH01 (hum.toLp u) = (μ ^ 2)⁻¹ • a := hres
  have hav' : valCLM a = hum.toLp u := hav
  rw [hres', map_smul, hav']

private noncomputable def radD (t : ℝ) : ℝ := t * Real.cos t - Real.sin t

private theorem hasDerivAt_radD (t : ℝ) : HasDerivAt radD (-t * Real.sin t) t := by
  have h1 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
  have h2 := h1.sub (Real.hasDerivAt_sin t)
  refine h2.congr_deriv (by ring)

private theorem radD_continuous : Continuous radD :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radD t).continuousAt

private theorem exists_muRoot (j : ℕ) :
    ∃ t ∈ Ioo (((j : ℝ) + 1) * Real.pi) (((j : ℝ) + 3 / 2) * Real.pi), radD t = 0 := by
  let a : ℝ := ((j : ℝ) + 1) * Real.pi
  let b : ℝ := ((j : ℝ) + 3 / 2) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hca : Real.cos a = (-1 : ℝ) ^ (j + 1) := by
    simpa [a, Nat.cast_succ] using Real.cos_nat_mul_pi (j + 1)
  have hsa : Real.sin a = 0 := by
    simpa [a, Nat.cast_succ] using Real.sin_nat_mul_pi (j + 1)
  have hbw : b = a + Real.pi / 2 := by dsimp [a, b]; ring
  have hcb : Real.cos b = 0 := by rw [hbw, Real.cos_add_pi_div_two, hsa, neg_zero]
  have hsb : Real.sin b = (-1 : ℝ) ^ (j + 1) := by rw [hbw, Real.sin_add_pi_div_two, hca]
  have hDa : radD a = a * (-1 : ℝ) ^ (j + 1) := by simp [radD, hca, hsa]
  have hDb : radD b = -((-1 : ℝ) ^ (j + 1)) := by simp [radD, hcb, hsb]
  have hap : 0 < a := mul_pos (by positivity) hpi
  rcases neg_one_pow_eq_or ℝ (j + 1) with h1 | hm1
  · have ha_pos : 0 < radD a := by rw [hDa, h1, mul_one]; exact hap
    have hb_neg : radD b < 0 := by rw [hDb, h1]; norm_num
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hab.le radD_continuous.continuousOn
      ⟨hb_neg.le, ha_pos.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, h0⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · have ha_neg : radD a < 0 := by rw [hDa, hm1]; linarith
    have hb_pos : 0 < radD b := by rw [hDb, hm1]; norm_num
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hab.le radD_continuous.continuousOn
      ⟨ha_neg.le, hb_pos.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, h0⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

private noncomputable def muRoot (j : ℕ) : ℝ :=
  Classical.choose (exists_muRoot j)

private theorem muRoot_mem (j : ℕ) :
    muRoot j ∈ Ioo (((j : ℝ) + 1) * Real.pi) (((j : ℝ) + 3 / 2) * Real.pi) :=
  (Classical.choose_spec (exists_muRoot j)).1

private theorem muRoot_eq (j : ℕ) : radD (muRoot j) = 0 :=
  (Classical.choose_spec (exists_muRoot j)).2

private theorem muRoot_sin (j : ℕ) : Real.sin (muRoot j) = muRoot j * Real.cos (muRoot j) := by
  have := muRoot_eq j; unfold radD at this; linarith

private theorem muRoot_pos (j : ℕ) : 0 < muRoot j :=
  lt_trans (mul_pos (by positivity) Real.pi_pos) (muRoot_mem j).1

private theorem muRoot_gt_three (j : ℕ) : 3 < muRoot j := by
  have h1 : Real.pi < muRoot j := by
    have hle : (1 : ℝ) * Real.pi ≤ ((j : ℝ) + 1) * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) Real.pi_pos.le
    linarith [(muRoot_mem j).1]
  have hpi3 : (3 : ℝ) < Real.pi := by
    have := Real.sin_lt (show (0 : ℝ) < Real.pi / 6 by positivity)
    rw [Real.sin_pi_div_six] at this; linarith
  linarith [hpi3]

private theorem muRoot_strictMono : StrictMono muRoot :=
  strictMono_nat_of_lt_succ fun j => by
    have h1 := (muRoot_mem j).2
    have h2 := (muRoot_mem (j + 1)).1
    rw [Nat.cast_succ] at h2
    have hpi := Real.pi_pos
    nlinarith

private theorem sin_ne_zero_on_half (j : ℕ) {s : ℝ}
    (hs1 : ((j : ℝ) + 1) * Real.pi < s) (hs2 : s < ((j : ℝ) + 2) * Real.pi) :
    Real.sin s ≠ 0 := by
  have hshift : s - ((j : ℝ) + 1) * Real.pi ∈ Ioo 0 Real.pi :=
    ⟨by linarith, by linarith⟩
  have hpos : 0 < Real.sin (s - ((j : ℝ) + 1) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi hshift.1 hshift.2
  have heq : Real.sin s = (-1 : ℝ) ^ (j + 1) * Real.sin (s - ((j : ℝ) + 1) * Real.pi) := by
    have hw : s = (s - ((j : ℝ) + 1) * Real.pi) + ((j + 1 : ℕ) : ℝ) * Real.pi := by
      rw [Nat.cast_succ]; ring
    conv_lhs => rw [hw]
    rw [Real.sin_add_nat_mul_pi, mul_comm]
  rw [heq]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hpos.ne'

private theorem radD_neg_on_zero_pi {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi) : radD t < 0 := by
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope radD (fun s => -s * Real.sin s) ht0
    radD_continuous.continuousOn (fun s _ => hasDerivAt_radD s)
  have hD0 : radD 0 = 0 := by simp [radD]
  have hs : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans_le ht1)
  have hneg : -c * Real.sin c < 0 := by nlinarith [hc.1]
  rw [hD0, sub_zero, sub_zero, eq_div_iff ht0.ne'] at hmv
  nlinarith

private theorem all_pos_roots_radD {t : ℝ} (ht : 0 < t) (h0 : radD t = 0) :
    ∃ j : ℕ, t = muRoot j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let k : ℕ := Nat.floor (t / Real.pi)
  have hk_lo : (k : ℝ) * Real.pi ≤ t := by
    have := Nat.floor_le (div_nonneg ht.le hpi.le) (a := t / Real.pi)
    exact (le_div_iff₀ hpi).mp this
  have hk_hi : t < ((k : ℝ) + 1) * Real.pi := by
    have := Nat.lt_floor_add_one (t / Real.pi)
    exact (div_lt_iff₀ hpi).mp this
  rcases Nat.eq_zero_or_pos k with hk0 | hkp
  · rw [hk0] at hk_hi
    simp only [Nat.cast_zero, zero_add, one_mul] at hk_hi
    exact absurd h0 (radD_neg_on_zero_pi ht hk_hi.le).ne
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
    rw [hj, Nat.cast_succ] at hk_lo hk_hi
    have hk_strict : ((j : ℝ) + 1) * Real.pi < t := lt_of_le_of_ne hk_lo fun heq => by
      rw [← heq] at h0
      have hc : Real.cos (((j : ℝ) + 1) * Real.pi) = (-1 : ℝ) ^ (j + 1) := by
        simpa [Nat.cast_succ] using Real.cos_nat_mul_pi (j + 1)
      have hs : Real.sin (((j : ℝ) + 1) * Real.pi) = 0 := by
        simpa [Nat.cast_succ] using Real.sin_nat_mul_pi (j + 1)
      simp only [radD, hc, hs, sub_zero, mul_eq_zero] at h0
      rcases h0 with h1 | h2
      · rcases h1 with h1a | h1b
        · linarith [Nat.cast_nonneg (α := ℝ) j]
        · exact hpi.ne' h1b
      · exact pow_ne_zero (j + 1) (by norm_num) h2
    have hlt_mid : t < ((j : ℝ) + 3 / 2) * Real.pi := by
      by_contra hge
      have hle : ((j : ℝ) + 3 / 2) * Real.pi ≤ t := le_of_not_gt hge
      let u : ℝ := t - ((j : ℝ) + 3 / 2) * Real.pi
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith
      have htw : t = (u + Real.pi / 2) + ((j + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [u]; rw [Nat.cast_succ]; ring
      have hct : Real.cos t = (-1 : ℝ) ^ (j + 1) * (-Real.sin u) := by
        rw [htw, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two, mul_comm]
      have hst : Real.sin t = (-1 : ℝ) ^ (j + 1) * Real.cos u := by
        rw [htw, Real.sin_add_nat_mul_pi, Real.sin_add_pi_div_two, mul_comm]
      have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu1⟩
      have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
      have hfac : radD t = (-1 : ℝ) ^ (j + 1) * (-(t * Real.sin u + Real.cos u)) := by
        simp only [radD, hct, hst]; ring
      have hne : radD t ≠ 0 := by
        rw [hfac]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by nlinarith [mul_nonneg ht.le hsu])
      exact hne h0
    refine ⟨j, ?_⟩
    by_contra hne
    have hrolle : ∀ a b : ℝ, ((j : ℝ) + 1) * Real.pi < a → a < b →
        b < ((j : ℝ) + 3 / 2) * Real.pi → radD a = 0 → radD b = 0 → False := by
      intro a b ha hab hb hda hdb
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope radD (fun s => -s * Real.sin s) hab
        radD_continuous.continuousOn (fun s _ => hasDerivAt_radD s)
      rw [hda, hdb, sub_self, zero_div] at hmv
      have hcp : 0 < c := lt_trans (mul_pos (by positivity) hpi) (ha.trans hc.1)
      have hsne : Real.sin c ≠ 0 :=
        sin_ne_zero_on_half j (ha.trans hc.1) ((hc.2.trans hb).trans (by nlinarith))
      exact mul_ne_zero (neg_ne_zero.mpr hcp.ne') hsne hmv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrolle t (muRoot j) hk_strict hlt (muRoot_mem j).2 h0 (muRoot_eq j)
    · exact hrolle (muRoot j) t (muRoot_mem j).1 hgt hlt_mid (muRoot_eq j) h0

private theorem radD_neg_below_muRoot0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < muRoot 0) :
    radD t < 0 := by
  by_cases hle : t ≤ Real.pi
  · exact radD_neg_on_zero_pi ht0 hle
  · have hgt : Real.pi < t := lt_of_not_ge hle
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope radD (fun s => -s * Real.sin s) ht1
      radD_continuous.continuousOn (fun s _ => hasDerivAt_radD s)
    have hm0 := muRoot_mem 0
    simp only [Nat.cast_zero, zero_add, one_mul] at hm0
    have hsc : Real.sin c < 0 := by
      have hshift : 0 < Real.sin (c - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hc.1]) (by linarith [hc.2, hm0.2])
      have : Real.sin c = -Real.sin (c - Real.pi) := by
        conv_lhs => rw [show c = (c - Real.pi) + Real.pi by ring]
        exact Real.sin_add_pi _
      linarith
    have hderiv_pos : 0 < -c * Real.sin c := by nlinarith [Real.pi_pos, hgt, hc.1]
    rw [muRoot_eq 0, zero_sub, eq_div_iff (sub_pos.mpr ht1).ne'] at hmv
    have : 0 < -radD t := by nlinarith [sub_pos.mpr ht1]
    linarith

private noncomputable def aH (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 3) * ((2 * k + 1).factorial : ℝ))

private noncomputable def aHG (d k : ℕ) : ℝ :=
  ((k + d).descFactorial d : ℝ) * aH (k + d)

private theorem aHG_bound (d k : ℕ) : |aHG d k| ≤ 1 / (k.factorial : ℝ) := by
  unfold aHG aH
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))),
    mul_one_div]
  rw [div_le_div_iff₀ (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Nat.cast_pos.mpr (Nat.factorial_pos k)), one_mul]
  have h1 : (k + d).descFactorial d * k.factorial = (k + d).factorial := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left d k)
    rwa [Nat.add_sub_cancel, mul_comm] at this
  have h2 : (k + d).factorial ≤ (2 * (k + d) + 1).factorial :=
    Nat.factorial_le (by omega)
  have h3 : ((k + d).descFactorial d : ℝ) * (k.factorial : ℝ) ≤
      ((2 * (k + d) + 1).factorial : ℝ) := by exact_mod_cast (h1 ▸ h2)
  have h4 : (1 : ℝ) ≤ 2 * ((k + d : ℕ) : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) (k + d)]
  nlinarith [Nat.cast_nonneg (α := ℝ) ((2 * (k + d) + 1).factorial)]

private theorem summable_aHG_dom (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => |aHG d k| * R ^ k) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (aHG_bound d k) (pow_nonneg hR k)) ?_
  simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial R

private theorem summable_aHG (d : ℕ) (s : ℝ) : Summable (fun k : ℕ => aHG d k * s ^ k) :=
  Summable.of_norm <| by
    simpa [abs_mul, abs_pow] using summable_aHG_dom d |s| (abs_nonneg s)

private noncomputable def radHG (d : ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, aHG d k * s ^ k

private theorem aHG_succ (d k : ℕ) : ((k + 1 : ℕ) : ℝ) * aHG d (k + 1) = aHG (d + 1) k := by
  unfold aHG
  have h1 : k + 1 + d = k + (d + 1) := by omega
  have h2 : (k + 1) * (k + (d + 1)).descFactorial d = (k + (d + 1)).descFactorial (d + 1) := by
    rw [Nat.descFactorial_succ, show k + (d + 1) - d = k + 1 by omega]
  rw [h1, ← mul_assoc]
  congr 1
  exact_mod_cast h2

private theorem hasDerivAt_radHG (d : ℕ) (s : ℝ) :
    HasDerivAt (radHG d) (radHG (d + 1) s) s := by
  let R : ℝ := |s| + 1
  have hRp : 0 < R := by positivity
  have hu : Summable (fun k : ℕ => |aHG d k| * ((k : ℝ) * R ^ (k - 1))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => le_rfl) ?_
    have heq : (fun k : ℕ => |aHG d (k + 1)| * (((k + 1 : ℕ) : ℝ) * R ^ k)) =
        fun k : ℕ => |aHG (d + 1) k| * R ^ k := by
      ext k
      have hnn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← aHG_succ d k, abs_mul, abs_of_nonneg hnn]
      ring
    simp only [Nat.add_sub_cancel, heq]
    exact summable_aHG_dom (d + 1) R hRp.le
  have hd : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt (fun x => aHG d k * x ^ k) (aHG d k * ((k : ℝ) * y ^ (k - 1))) y := by
    intro k y _
    simpa using (hasDerivAt_pow k y).const_mul (aHG d k)
  have hbd : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖aHG d k * ((k : ℝ) * y ^ (k - 1))‖ ≤ |aHG d k| * ((k : ℝ) * R ^ (k - 1)) := by
    intro k y hy
    have hyR : |y| ≤ R := by simpa [Real.dist_eq] using (show |y| <
      R by simpa [Real.dist_eq] using hy).le
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkn, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyR _) (Nat.cast_nonneg _))
      (abs_nonneg _)
  have hs_mem : s ∈ Metric.ball (0 : ℝ) R := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith
  have hres := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hd hbd (Metric.mem_ball_self hRp)
    (summable_aHG d 0) hs_mem
  have hval : (∑' k : ℕ, aHG d k * ((k : ℝ) * s ^ (k - 1))) = radHG (d + 1) s := by
    have hsm : Summable (fun k : ℕ => aHG d k * ((k : ℝ) * s ^ (k - 1))) :=
      Summable.of_norm_bounded hu (fun k => hbd k s hs_mem)
    rw [hsm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun k => ?_
    rw [← aHG_succ d k]; ring
  rwa [hval] at hres

private theorem contDiff_nat_radHG : ∀ (m d : ℕ), ContDiff ℝ m (radHG d)
  | 0, d => contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun s => (hasDerivAt_radHG d s).continuousAt)
  | m + 1, d => (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
      ⟨fun s => (hasDerivAt_radHG d s).differentiableAt, by simp,
        by
          have heq : deriv (radHG d) = radHG (d + 1) :=
            funext fun s => (hasDerivAt_radHG d s).deriv
          rw [heq]; exact contDiff_nat_radHG m (d + 1)⟩

private theorem contDiff_radHG (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radHG d) :=
  contDiff_infty.mpr fun m => contDiff_nat_radHG m d

private noncomputable def radH : ℝ → ℝ := radHG 0
private noncomputable def radH1 : ℝ → ℝ := radHG 1
private noncomputable def radH2 : ℝ → ℝ := radHG 2

private theorem radH_eq (s : ℝ) : radH s = ∑' k : ℕ, aH k * s ^ k := by
  simp [radH, radHG, aHG]

private theorem radH_zero : radH 0 = 1 / 3 := by
  rw [radH_eq, (by simpa [aHG] using summable_aHG 0 0 : Summable fun k => aH k * (0 : ℝ) ^ k)
    |>.tsum_eq_zero_add]
  simp [aH]

private theorem radH_sq {t : ℝ} (ht : t ≠ 0) :
    radH (t ^ 2) = (Real.sin t - t * Real.cos t) / t ^ 3 := by
  rw [eq_div_iff (pow_ne_zero 3 ht), radH_eq, ← tsum_mul_right]
  have hsin := Real.hasSum_sin t
  have hcos := (Real.hasSum_cos t).mul_left t
  have hsub := hsin.sub hcos
  have hterm0 : ((-1 : ℝ) ^ 0 * t ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) -
      t * ((-1 : ℝ) ^ 0 * t ^ (2 * 0) / ((2 * 0).factorial : ℝ)) = 0 := by simp
  have htsum := hsub.tsum_eq
  rw [hsub.summable.tsum_eq_zero_add, hterm0, zero_add] at htsum
  rw [← htsum]
  refine tsum_congr fun k => ?_
  unfold aH
  have hf1 : ((2 * (k + 1) + 1).factorial : ℝ) =
      (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
    have hnat : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      ring
    exact_mod_cast hnat
  have hf2 : ((2 * (k + 1)).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
    have hnat : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast hnat
  have hfk_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h23_ne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h22_ne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hpow1 : t ^ (2 * (k + 1) + 1) = (t ^ 2) ^ k * t ^ 3 := by ring
  have hpow2 : t * ((-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * ((t ^ 2) ^ k * t ^ 3) / ((2 * (k + 1)).factorial : ℝ) := by ring
  rw [hpow2, hpow1, hf1, hf2, pow_succ (-1 : ℝ)]
  field_simp
  ring

private theorem radH_ode (s : ℝ) : 10 * radH1 s + 4 * s * radH2 s = -radH s := by
  have hs0 := summable_aHG 0 s
  have hs1 := (summable_aHG 1 s).mul_left 10
  have hs2 : Summable (fun k : ℕ => 4 * aHG 2 k * s ^ (k + 1)) := by
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      ((summable_aHG 2 s).mul_left (4 * s))
  have h2_eq : 4 * s * radH2 s = ∑' k : ℕ, (if k = 0 then 0 else 4 * aHG 2 (k - 1) * s ^ k) := by
    have hsh : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else 4 * aHG 2 (k - 1) * s ^ k) := by
      rw [← summable_nat_add_iff 1]
      simpa using hs2
    rw [hsh.tsum_eq_zero_add]
    simp only [if_true, zero_add, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [radH2, radHG, ← tsum_mul_left]
    refine tsum_congr fun k => by ring
  have h1_eq : 10 * radH1 s = ∑' k : ℕ, 10 * aHG 1 k * s ^ k := by
    rw [radH1, radHG, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have hsh : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else 4 * aHG 2 (k - 1) * s ^ k) := by
    rw [← summable_nat_add_iff 1]; simpa using hs2
  have hs1' : Summable (fun k : ℕ => 10 * aHG 1 k * s ^ k) := by
    simpa [mul_assoc] using hs1
  rw [h1_eq, h2_eq, ← hs1'.tsum_add hsh, radH, radHG, ← tsum_neg]
  refine tsum_congr fun k => ?_
  have hcoef : 10 * aHG 1 k + (if k = 0 then 0 else 4 * aHG 2 (k - 1)) = -aHG 0 k := by
    have hcoeff_all : ((4 * (k : ℝ) + 10) * ((k : ℝ) + 1)) * aH (k + 1) = -aH k := by
      unfold aH
      have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
          (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
        have hn : (2 * (k + 1) + 1).factorial =
            (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
            show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
        exact_mod_cast hn
      have hfne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have h3 : (2 * ((k + 1 : ℕ) : ℝ) + 3) ≠ 0 := by positivity
      rw [hfac, pow_succ (-1 : ℝ), Nat.cast_succ]
      field_simp
      ring
    cases k with
    | zero =>
      simp only [if_true, add_zero, aHG, zero_add, Nat.descFactorial_self, Nat.factorial_one,
        Nat.cast_one, one_mul]
      simpa using hcoeff_all
    | succ m =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, aHG, Nat.descFactorial_one,
        Nat.descFactorial_zero, Nat.cast_one, one_mul, show m + 2 = m + 1 + 1 by omega]
      have hd2 : ((m + 1 + 1).descFactorial 2 : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
        have hn : (m + 1 + 1).descFactorial 2 = (m + 2) * (m + 1) := by
          simp [Nat.descFactorial_succ]; ring
        exact_mod_cast hn
      rw [hd2, ← hcoeff_all]
      simp only [Nat.cast_succ]; ring
  by_cases hk : k = 0 <;> simp only [hk, if_true, if_false] at hcoef ⊢
  · calc 10 * aHG 1 0 * s ^ 0 + 0 = (10 * aHG 1 0 + 0) * s ^ 0 := by ring
      _ = (-aHG 0 0) * s ^ 0 := by rw [hcoef]
      _ = -(aHG 0 0 * s ^ 0) := by ring
  · calc 10 * aHG 1 k * s ^ k + 4 * aHG 2 (k - 1) * s ^ k
        = (10 * aHG 1 k + 4 * aHG 2 (k - 1)) * s ^ k := by ring
      _ = (-aHG 0 k) * s ^ k := by rw [hcoef]
      _ = -(aHG 0 k * s ^ k) := by ring

private theorem radH_ge_three_tenths {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (3 : ℝ) / 10 ≤ radH s := by
  have hsm : Summable (fun k : ℕ => aH k * s ^ k) := by
    simpa [aHG] using summable_aHG 0 s
  rw [radH_eq, hsm.tsum_eq_zero_add]
  have hsm1 : Summable (fun k : ℕ => aH (k + 1) * s ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsm
  rw [hsm1.tsum_eq_zero_add]
  have hsm2 : Summable (fun k : ℕ => aH (k + 2) * s ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsm
  have hpair : 0 ≤ ∑' k : ℕ, aH (k + 2) * s ^ (k + 2) := by
    have hnn : ∀ m : ℕ, 0 ≤ aH (2 * m + 2) * s ^ (2 * m + 2) +
        aH (2 * m + 3) * s ^ (2 * m + 3) := fun m => by
      unfold aH
      have hp1 : (-1 : ℝ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
      have hp2 : (-1 : ℝ) ^ (2 * m + 3) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
      rw [hp1, hp2]
      have hd1 : (0 : ℝ) < (2 * ((2 * m + 2 : ℕ) : ℝ) + 3) *
          ((2 * (2 * m + 2) + 1).factorial : ℝ) := by positivity
      have hd_le : (2 * ((2 * m + 2 : ℕ) : ℝ) + 3) * ((2 * (2 * m + 2) + 1).factorial : ℝ) ≤
          (2 * ((2 * m + 3 : ℕ) : ℝ) + 3) * ((2 * (2 * m + 3) + 1).factorial : ℝ) := by
        refine mul_le_mul (by push_cast; linarith) ?_ (by positivity) (by positivity)
        exact_mod_cast Nat.factorial_le (by omega)
      have hcoef : 1 / ((2 * ((2 * m + 3 : ℕ) : ℝ) + 3) *
            ((2 * (2 * m + 3) + 1).factorial : ℝ)) ≤
          1 / ((2 * ((2 * m + 2 : ℕ) : ℝ) + 3) *
            ((2 * (2 * m + 2) + 1).factorial : ℝ)) :=
        one_div_le_one_div_of_le hd1 hd_le
      have hspow : s ^ (2 * m + 3) ≤ s ^ (2 * m + 2) := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 _) hs1
      have hmul : (1 / ((2 * ((2 * m + 3 : ℕ) : ℝ) + 3) *
            ((2 * (2 * m + 3) + 1).factorial : ℝ))) * s ^ (2 * m + 3) ≤
          (1 / ((2 * ((2 * m + 2 : ℕ) : ℝ) + 3) *
            ((2 * (2 * m + 2) + 1).factorial : ℝ))) * s ^ (2 * m + 2) :=
        mul_le_mul hcoef hspow (pow_nonneg hs0 _) (by positivity)
      rw [neg_div, neg_mul]; linarith
    have hpart : ∀ N : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 * N), aH (k + 2) * s ^ (k + 2) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        exact add_nonneg ih (hnn m)
    exact ge_of_tendsto (hsm2.hasSum.tendsto_sum_nat.comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))) (Eventually.of_forall hpart)
  have ht0 : aH 0 * s ^ 0 = 1 / 3 := by simp [aH]
  have ht1 : aH 1 * s ^ 1 = -(s / 30) := by
    unfold aH; norm_num; ring
  rw [ht0, show aH (0 + 1) * s ^ (0 + 1) = aH 1 * s ^ 1 from rfl, ht1]
  have htail : (∑' k : ℕ, aH (k + 1 + 1) * s ^ (k + 1 + 1)) =
      ∑' k : ℕ, aH (k + 2) * s ^ (k + 2) := rfl
  rw [htail]
  linarith

private theorem radH_pos_below_muRoot0 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < muRoot 0 ^ 2) :
    0 < radH s := by
  rcases eq_or_lt_of_le hs0 with rfl | hsp
  · rw [radH_zero]; norm_num
  · let t : ℝ := Real.sqrt s
    have htp : 0 < t := Real.sqrt_pos.mpr hsp
    have htsq : t ^ 2 = s := Real.sq_sqrt hsp.le
    have htlt : t < muRoot 0 := by
      have := Real.sqrt_lt_sqrt hsp.le hs1
      rwa [Real.sqrt_sq (muRoot_pos 0).le] at this
    rw [← htsq, radH_sq htp.ne']
    have hd := radD_neg_below_muRoot0 htp htlt
    unfold radD at hd
    exact div_pos (by linarith) (pow_pos htp 3)

private noncomputable def psi (μ : ℝ) (x : Eucl 5) : ℝ :=
  -μ ^ 3 * radH (μ ^ 2 * ‖x‖ ^ 2)

private theorem contDiff_norm_sq_eucl5 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Eucl 5 => ‖x‖ ^ 2) := by
  have heq : (fun x : Eucl 5 => ‖x‖ ^ 2) = fun x : Eucl 5 => ∑ i : Fin 5, x i ^ 2 :=
    funext norm_sq_eucl
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).contDiff).pow 2

private theorem psi_smooth (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi μ) :=
  contDiff_const.mul ((contDiff_radHG 0).comp (contDiff_const.mul contDiff_norm_sq_eucl5))

private theorem partialDeriv_norm_sq (i : Fin 5) (x : Eucl 5) :
    partialDeriv i (fun y : Eucl 5 => ‖y‖ ^ 2) x = 2 * x i := by
  have heq : (fun y : Eucl 5 => ‖y‖ ^ 2) = fun y : Eucl 5 => ∑ j : Fin 5, y j ^ 2 :=
    funext norm_sq_eucl
  rw [heq, partialDeriv, (hasFDerivAt_norm_sq_eucl x).fderiv, sum_apply]
  simp only [smul_apply, smul_eq_mul]
  change ∑ j : Fin 5, 2 * x j * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = 2 * x i
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem partialDeriv_psi (μ : ℝ) (i : Fin 5) (x : Eucl 5) :
    partialDeriv i (psi μ) x = -2 * μ ^ 5 * radH1 (μ ^ 2 * ‖x‖ ^ 2) * x i := by
  have h1 : HasFDerivAt (fun y : Eucl 5 => μ ^ 2 * ‖y‖ ^ 2)
      (μ ^ 2 • (∑ j : Fin 5, (2 * x j) • (EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ))) x := by
    simpa only [← norm_sq_eucl] using (hasFDerivAt_norm_sq_eucl x).const_mul (μ ^ 2)
  have h2 : HasFDerivAt (fun y : Eucl 5 => radH (μ ^ 2 * ‖y‖ ^ 2))
      (radH1 (μ ^ 2 * ‖x‖ ^ 2) •
        (μ ^ 2 • (∑ j : Fin 5, (2 * x j) • (EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)))) x :=
    (hasDerivAt_radHG 0 (μ ^ 2 * ‖x‖ ^ 2)).comp_hasFDerivAt x h1
  have h3 := h2.const_mul (-μ ^ 3)
  change HasFDerivAt (psi μ) _ x at h3
  rw [partialDeriv, h3.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  have hs : ∑ j : Fin 5, 2 * x j * ((EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)
      (EuclideanSpace.single i 1)) = 2 * x i := by
    change ∑ j : Fin 5, 2 * x j * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = 2 * x i
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [hs]; ring

private theorem laplacian_psi (μ : ℝ) (x : Eucl 5) :
    (∑ i : Fin 5, partialDeriv i (partialDeriv i (psi μ)) x) = -μ ^ 2 * psi μ x := by
  have hterm : ∀ i : Fin 5, partialDeriv i (partialDeriv i (psi μ)) x =
      -2 * μ ^ 5 * radH1 (μ ^ 2 * ‖x‖ ^ 2) -
        4 * μ ^ 7 * radH2 (μ ^ 2 * ‖x‖ ^ 2) * x i ^ 2 := fun i => by
    have hfn : partialDeriv i (psi μ) =
        fun y : Eucl 5 => (-2 * μ ^ 5 * radH1 (μ ^ 2 * ‖y‖ ^ 2)) * y i :=
      funext fun y => partialDeriv_psi μ i y
    rw [hfn]
    have hns : HasFDerivAt (fun y : Eucl 5 => μ ^ 2 * ‖y‖ ^ 2)
        (μ ^ 2 • (∑ j : Fin 5, (2 * x j) • (EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ))) x := by
      simpa only [← norm_sq_eucl] using (hasFDerivAt_norm_sq_eucl x).const_mul (μ ^ 2)
    have ha := ((hasDerivAt_radHG 1 (μ ^ 2 * ‖x‖ ^ 2)).comp_hasFDerivAt x hns).const_mul
      (-2 * μ ^ 5)
    have hb : HasFDerivAt (fun y : Eucl 5 => y i) (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).hasFDerivAt
    have hab := ha.mul hb
    change HasFDerivAt (fun y : Eucl 5 => -2 * μ ^ 5 * radH1 (μ ^ 2 * ‖y‖ ^ 2) * y i) _ x at hab
    rw [partialDeriv, hab.fderiv]
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, Function.comp_apply]
    change -2 * μ ^ 5 * radH1 (μ ^ 2 * ‖x‖ ^ 2) * _ + x i * (-2 * μ ^ 5 * (radH2 (μ ^ 2 *
      ‖x‖ ^ 2) * (μ ^ 2 * _))) = _
    have hs : ∑ j : Fin 5, 2 * x j * ((EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)) = 2 * x i := by
      change ∑ j : Fin 5, 2 * x j * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = 2 * x i
      simp [EuclideanSpace.single, PiLp.single_apply]
    have hpi : (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ) : Eucl 5) i = 1
      simp [EuclideanSpace.single]
    rw [hs, hpi]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← norm_sq_eucl]
  have hode := radH_ode (μ ^ 2 * ‖x‖ ^ 2)
  unfold psi
  calc (5 : ℝ) * (-2 * μ ^ 5 * radH1 (μ ^ 2 * ‖x‖ ^ 2)) -
        4 * μ ^ 7 * radH2 (μ ^ 2 * ‖x‖ ^ 2) * ‖x‖ ^ 2
      = -μ ^ 5 * (10 * radH1 (μ ^ 2 * ‖x‖ ^ 2) +
          4 * (μ ^ 2 * ‖x‖ ^ 2) * radH2 (μ ^ 2 * ‖x‖ ^ 2)) := by ring
    _ = -μ ^ 5 * (-radH (μ ^ 2 * ‖x‖ ^ 2)) := by rw [hode]
    _ = -μ ^ 2 * (-μ ^ 3 * radH (μ ^ 2 * ‖x‖ ^ 2)) := by ring

private theorem psi_weak_test (μ : ℝ) {φ : Eucl 5 → ℝ} (hφ : IsTestFunction ball5 φ) :
    (∑ i : Fin 5, ∫ x in ball5, partialDeriv i (psi μ) x * partialDeriv i φ x) =
      μ ^ 2 * ∫ x in ball5, psi μ x * φ x := by
  have hibp : ∀ i : Fin 5, ∫ x in ball5, partialDeriv i (psi μ) x * partialDeriv i φ x =
      - ∫ x in ball5, partialDeriv i (partialDeriv i (psi μ)) x * φ x := fun i =>
    ibp_c1_test i (contDiff_partialDeriv i (k :=
      (1 : ℕ∞)) ((psi_smooth μ).of_le (WithTop.coe_le_coe.mpr le_top))) hφ
  rw [Finset.sum_congr rfl (fun i _ => (hibp i).trans (integral_neg _).symm)]
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      IntegrableOn (fun x => -(partialDeriv i (partialDeriv i (psi μ)) x * φ x)) ball5 volume :=
    fun i _ => (((contDiff_partialDeriv i (k := (0 : ℕ∞))
      (contDiff_partialDeriv i (k :=
        (1 : ℕ∞)) ((psi_smooth μ).of_le (WithTop.coe_le_coe.mpr le_top)))).continuous.mul
        hφ.1.continuous).neg.integrable_of_hasCompactSupport
          (hφ.2.1.mul_left.neg)).restrict
  rw [← integral_finsetSum _ hi]
  have hcongr : ∫ x in ball5, ∑ i : Fin 5, -(partialDeriv i (partialDeriv i (psi μ)) x * φ x) =
      ∫ x in ball5, μ ^ 2 * (psi μ x * φ x) := by
    refine setIntegral_congr_fun ball5_meas fun x _ => ?_
    have : ∑ i : Fin 5, -(partialDeriv i (partialDeriv i (psi μ)) x * φ x) =
        -(∑ i : Fin 5, partialDeriv i (partialDeriv i (psi μ)) x) * φ x := by
      rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [this, laplacian_psi]; ring
  rw [hcongr, integral_const_mul]

private noncomputable def radEig1D (μ r : ℝ) : ℝ :=
  μ * Real.cos (μ * r) - Real.sin (μ * r) / r

private theorem psi_eq_radEig1D {μ : ℝ} (hμ : 0 < μ) {x : Eucl 5} (hx : x ≠ 0) :
    psi μ x = radEig1D μ ‖x‖ / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : μ * ‖x‖ ≠ 0 := mul_ne_zero hμ.ne' hr.ne'
  unfold psi radEig1D
  rw [show μ ^ 2 * ‖x‖ ^ 2 = (μ * ‖x‖) ^ 2 by ring, radH_sq ht]
  field_simp
  ring

private theorem radH_sq_eq_radEig1D {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    -μ ^ 3 * radH (μ ^ 2 * r ^ 2) = radEig1D μ r / r ^ 2 := by
  have ht : μ * r ≠ 0 := mul_ne_zero hμ.ne' hr.ne'
  unfold radEig1D
  rw [show μ ^ 2 * r ^ 2 = (μ * r) ^ 2 by ring, radH_sq ht]
  field_simp
  ring

private theorem one_quarter_pos : (0 : ℝ) < 1 / 4 := by
  norm_num

private theorem one_quarter_lt_half : (1 : ℝ) / 4 < 1 / 2 := by
  norm_num

private noncomputable def stepClamp : ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, one_quarter_pos, one_quarter_lt_half⟩
  fun t => if t ≤ 0 then 1 else b t

private theorem stepClamp_smooth : ContDiff ℝ (⊤ : ℕ∞) stepClamp := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 1 / 4
  · have hev : stepClamp =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      change (if s ≤ 0 then (1 : ℝ) else b s) = 1
      by_cases hs0 : s ≤ 0
      · simp [hs0]
      · rw [if_neg hs0]
        exact b.one_of_mem_closedBall (by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (lt_of_not_ge hs0)]
          exact le_of_lt hs)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < t := by linarith
    have hev : stepClamp =ᶠ[nhds t] b := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s (hs : 0 < s)
      change (if s ≤ 0 then (1 : ℝ) else b s) = b s
      rw [if_neg (not_le_of_gt hs)]
    exact (b.contDiff (n := (⊤ : ℕ∞))).contDiffAt.congr_of_eventuallyEq hev

private theorem stepClamp_one {t : ℝ} (ht : t ≤ 0) : stepClamp t = 1 := if_pos ht

private theorem stepClamp_zero {t : ℝ} (ht : 1 / 2 ≤ t) : stepClamp t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change (if t ≤ 0 then (1 : ℝ) else b t) = 0
  rw [if_neg (by linarith)]
  exact b.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact ht)

private theorem stepClamp_bounds (t : ℝ) : 0 ≤ stepClamp t ∧ stepClamp t ≤ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  change 0 ≤ (if t ≤ 0 then (1 : ℝ) else b t) ∧ (if t ≤ 0 then (1 : ℝ) else b t) ≤ 1
  by_cases ht : t ≤ 0
  · simp [ht]
  · simp [ht, b.nonneg, b.le_one]

private theorem contDiff_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun m =>
    ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (hf.of_le (WithTop.coe_le_coe.mpr le_top))).2.2

private theorem stepClamp_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv stepClamp t| ≤ M := by
  have hc : Continuous (deriv stepClamp) :=
    (contDiff_deriv_of_top stepClamp_smooth).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have hd0 : deriv stepClamp t = 0 := by
      rcases ht with hlt | hgt
      · have hev : stepClamp =ᶠ[nhds t] (fun _ => (1 : ℝ)) := by
          filter_upwards [isOpen_Iio.mem_nhds (hlt.trans (by norm_num : (-1 : ℝ) < 0))]
            with s (hs : s < 0)
          exact stepClamp_one hs.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : stepClamp =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (lt_trans (by norm_num : (1 : ℝ) / 2 < 1) hgt)]
            with s (hs : 1 / 2 < s)
          exact stepClamp_zero hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hd0, abs_zero]; exact le_max_right _ _

private theorem psi_mem_H01 (j : ℕ) :
    IsH01WithGrad ball5 (psi (muRoot j)) (fun i => partialDeriv i (psi (muRoot j))) := by
  let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
  let μ : ℝ := muRoot j
  have hμ : 0 < μ := muRoot_pos j
  have hpsi_mem : MemLp (psi μ) 2 muB := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Eucl 5) 1).exists_bound_of_continuousOn
      (psi_smooth μ).continuous.continuousOn
    exact MemLp.of_bound (psi_smooth μ).continuous.aestronglyMeasurable C
      ((ae_restrict_iff' ball5_meas).mpr (ae_of_all _ fun x hx =>
        hC x (Metric.ball_subset_closedBall hx)))
  have hdpsi_mem : ∀ i : Fin 5, MemLp (partialDeriv i (psi μ)) 2 muB := fun i => by
    have hc : Continuous (partialDeriv i (psi μ)) :=
      (contDiff_partialDeriv i (k :=
        (0 : ℕ∞)) ((psi_smooth μ).of_le (WithTop.coe_le_coe.mpr le_top))).continuous
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Eucl 5) 1).exists_bound_of_continuousOn
      hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_iff' ball5_meas).mpr (ae_of_all _ fun x hx =>
        hC x (Metric.ball_subset_closedBall hx)))
  obtain ⟨M1, hM1_nn, hM1⟩ : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ s ∈ Icc (0 : ℝ) (μ ^ 2), |radH1 s| ≤ M1 := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (μ ^ 2)) (contDiff_radHG 1).continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun s hs => le_trans ?_ (le_max_left _ _)⟩
    have := hC s hs; rwa [Real.norm_eq_abs] at this
  have hradH_one : radH (μ ^ 2) = 0 := by
    rw [radH_sq hμ.ne']
    have := muRoot_eq j; change μ * Real.cos μ - Real.sin μ = 0 at this
    rw [show Real.sin μ - μ * Real.cos μ = 0 by linarith, zero_div]
  have hpsi_lip : ∀ x ∈ ball5, |psi μ x| ≤ 2 * μ ^ 5 * M1 * (1 - ‖x‖) := by
    intro x hx
    have hnx : ‖x‖ < 1 := by simpa [ball5] using hx
    have hs_lt : μ ^ 2 * ‖x‖ ^ 2 < μ ^ 2 := by
      have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      nlinarith [sq_pos_of_pos hμ]
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope radH radH1 hs_lt
      (contDiff_radHG 0).continuous.continuousOn (fun s _ => hasDerivAt_radHG 0 s)
    rw [hradH_one, zero_sub, eq_div_iff (sub_pos.mpr hs_lt).ne'] at hmv
    have hrh : |radH (μ ^ 2 * ‖x‖ ^ 2)| ≤ M1 * (μ ^ 2 * (1 - ‖x‖ ^ 2)) := by
      have heq : radH (μ ^ 2 * ‖x‖ ^ 2) = -(radH1 c * (μ ^ 2 - μ ^ 2 * ‖x‖ ^ 2)) := by linarith
      rw [heq, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hs_lt),
        show μ ^ 2 - μ ^ 2 * ‖x‖ ^ 2 = μ ^ 2 * (1 - ‖x‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (hM1 c ⟨lt_of_le_of_lt (by positivity) hc.1 |>.le, hc.2.le⟩)
        (by linarith [sub_pos.mpr hs_lt])
    have h12 : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
    unfold psi
    rw [abs_mul, abs_neg, abs_of_pos (pow_pos hμ 3)]
    calc μ ^ 3 * |radH (μ ^ 2 * ‖x‖ ^ 2)|
        ≤ μ ^ 3 * (M1 * (μ ^ 2 * (2 * (1 - ‖x‖)))) :=
          mul_le_mul_of_nonneg_left
            (hrh.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h12 (sq_nonneg μ)) hM1_nn))
            (pow_nonneg hμ.le 3)
      _ = 2 * μ ^ 5 * M1 * (1 - ‖x‖) := by ring
  obtain ⟨Mc, hMc_nn, hMc⟩ := stepClamp_deriv_bound
  let rIn : ℕ → ℝ := fun n => 1 - 2 / ((n : ℝ) + 4)
  let cut : ℕ → Eucl 5 → ℝ := fun n x =>
    stepClamp (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))
  let u : ℕ → Eucl 5 → ℝ := fun n x => cut n x * psi μ x
  have hu_test : ∀ n : ℕ, IsTestFunction ball5 (u n) := fun n => by
    have hcut_sm : ContDiff ℝ (⊤ : ℕ∞) (cut n) :=
      stepClamp_smooth.comp (contDiff_const.mul (contDiff_norm_sq_eucl5.sub contDiff_const))
    have hts : tsupport (u n) ⊆ Metric.closedBall 0 (1 - 1 / ((n : ℝ) + 4)) := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      have hge : 1 - 1 / ((n : ℝ) + 4) ≤ ‖x‖ := (lt_of_not_ge hgt).le
      have hN : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hNp : (0 : ℝ) < (n : ℝ) + 4 := by linarith
      have hr_nn : 0 ≤ rIn n := by
        dsimp [rIn]; rw [sub_nonneg, div_le_one hNp]; linarith
      have hdiff : 1 / ((n : ℝ) + 4) ≤ ‖x‖ ^ 2 - (rIn n) ^ 2 := by
        have h1 : 1 / ((n : ℝ) + 4) ≤ ‖x‖ - rIn n := by
          dsimp [rIn]
          have : 1 - 1 / ((n : ℝ) + 4) - (1 - 2 / ((n : ℝ) + 4)) = 1 / ((n : ℝ) + 4) := by ring
          linarith
        have h2 : (1 : ℝ) ≤ ‖x‖ + rIn n := by
          have : (3 : ℝ) / ((n : ℝ) + 4) ≤ 1 := by rw [div_le_one hNp]; linarith
          have heqr : rIn n = 1 - 2 / ((n : ℝ) + 4) := rfl
          have : 1 - 1 / ((n : ℝ) + 4) + (1 - 2 / ((n : ℝ) + 4)) =
              2 - 3 / ((n : ℝ) + 4) := by ring
          linarith
        calc 1 / ((n : ℝ) + 4) = (1 / ((n : ℝ) + 4)) * 1 := (mul_one _).symm
          _ ≤ (‖x‖ - rIn n) * (‖x‖ + rIn n) :=
              mul_le_mul h1 h2 zero_le_one ((by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 4)).trans h1)
          _ = ‖x‖ ^ 2 - (rIn n) ^ 2 := by ring
      have harg : (1 : ℝ) / 2 ≤ ((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hdiff hNp.le
        rw [mul_one_div_cancel hNp.ne'] at this
        linarith
      exact hx (by simp [u, cut, stepClamp_zero harg])
    refine ⟨hcut_sm.mul (psi_smooth μ),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        ((subset_tsupport _).trans hts),
      hts.trans (Metric.closedBall_subset_ball (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith))⟩
  have hcut_one : ∀ (n : ℕ) (x : Eucl 5), ‖x‖ ≤ rIn n → cut n x = 1 := fun n x hx => by
    refine stepClamp_one (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    have hr_nn : 0 ≤ rIn n := by
      dsimp [rIn]; rw [sub_nonneg, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [norm_nonneg x]
  have hcut_pd : ∀ (n : ℕ) (i : Fin 5) (x : Eucl 5),
      partialDeriv i (cut n) x =
        deriv stepClamp (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2)) *
          (2 * ((n : ℝ) + 4) * x i) := fun n i x => by
    have hns : HasFDerivAt (fun y : Eucl 5 => ((n : ℝ) + 4) * (‖y‖ ^ 2 - (rIn n) ^ 2))
        (((n : ℝ) + 4) • (∑ j : Fin 5, (2 * x j) • (EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)))
        x := by
      simpa only [← norm_sq_eucl] using ((hasFDerivAt_norm_sq_eucl x).sub_const _).const_mul _
    have hsc := (stepClamp_smooth.differentiable (by simp)
      (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))).hasDerivAt.comp_hasFDerivAt x hns
    change HasFDerivAt (cut n) _ x at hsc
    rw [partialDeriv, hsc.fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    have hs : ∑ j : Fin 5, 2 * x j * ((EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)) = 2 * x i := by
      change ∑ j : Fin 5, 2 * x j * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = 2 * x i
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hs]; ring
  have hshell_vol : Tendsto (fun n : ℕ => (volume (ball5 \ Metric.closedBall 0 (rIn n))).toReal)
      atTop (nhds 0) := by
    have heq : ∀ n : ℕ, (volume (ball5 \ Metric.closedBall 0 (rIn n))).toReal =
        volB * (1 - (rIn n) ^ 5) := fun n => by
      have hr0 : 0 ≤ rIn n := by
        dsimp [rIn]; rw [sub_nonneg, div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hr1 : rIn n < 1 := by
        have : (0 : ℝ) < 2 / ((n : ℝ) + 4) := by positivity
        change 1 - 2 / ((n : ℝ) + 4) < 1; linarith
      have hcfin : volume (Metric.closedBall (0 : Eucl 5) (rIn n)) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      rw [ball5, measure_sdiff (Metric.closedBall_subset_ball hr1)
        measurableSet_closedBall.nullMeasurableSet hcfin,
        volume_ball5_radius 1 zero_le_one, volume_closedBall5_radius (rIn n) hr0,
        ← ENNReal.ofReal_sub _ (mul_nonneg volB_pos.le (by positivity)),
        one_pow, mul_one, show volB - volB * rIn n ^ 5 = volB * (1 - rIn n ^ 5) by ring,
        ENNReal.toReal_ofReal (mul_nonneg volB_pos.le
          (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)))]
    simp_rw [heq]
    have hr_t : Tendsto rIn atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 4)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
      simpa [rIn] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr_t.pow 5)).const_mul volB
  have hshell_l2 : ∀ (w : ℕ → Eucl 5 → ℝ) (B : ℝ), 0 ≤ B →
      (∀ n, MemLp (w n) 2 muB) →
      (∀ n, ∀ x ∈ ball5, ‖x‖ ≤ rIn n → w n x = 0) →
      (∀ n, ∀ x ∈ ball5, |w n x| ≤ B) →
      Tendsto (fun n => eLpNorm (w n) 2 muB) atTop (nhds 0) := by
    intro w B hB hwm hw0 hwb
    have hsq_le : ∀ n, ‖(hwm n).toLp (w n)‖ ^ 2 ≤
        B ^ 2 * (volume (ball5 \ Metric.closedBall 0 (rIn n))).toReal := fun n => by
      rw [l2b_norm_sq (hwm n)]
      let S : Set (Eucl 5) := ball5 \ Metric.closedBall 0 (rIn n)
      have hSm : MeasurableSet S := ball5_meas.diff measurableSet_closedBall
      have hSfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset)
        volume_ball5_lt_top).ne
      have heq : ∫ x in ball5, (w n x) ^ 2 = ∫ x in S, (w n x) ^ 2 := by
        rw [← integral_indicator ball5_meas, ← integral_indicator hSm]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ ball5
        swap
        · have : x ∉ S := fun hs => hx hs.1
          simp [hx, this]
        by_cases hxr : x ∈ Metric.closedBall (0 : Eucl 5) (rIn n)
        · have hns : x ∉ S := fun hs => hs.2 hxr
          have hn : ‖x‖ ≤ rIn n := by simpa using hxr
          simp [hx, hns, hw0 n x hx hn]
        · have hms : x ∈ S := ⟨hx, hxr⟩
          simp [hx, hms]
      rw [heq]
      calc ∫ x in S, (w n x) ^ 2 ≤ ∫ _ in S, B ^ 2 :=
            setIntegral_mono_on ((hwm n).integrable_sq.mono_measure
              (Measure.restrict_mono sdiff_subset le_rfl))
              (integrableOn_const (hs := hSfin)) hSm fun x hx => by
                rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (w n x)]) (hwb n x hx.1)
        _ = B ^ 2 * (volume S).toReal := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
    have hnorm_t : Tendsto (fun n => ‖(hwm n).toLp (w n)‖) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => Real.le_sqrt_of_sq_le (hsq_le n)) ?_
      have h1 : Tendsto (fun n => B ^ 2 * (volume (ball5 \ Metric.closedBall 0 (rIn n))).toReal)
          atTop (nhds 0) := by simpa using hshell_vol.const_mul (B ^ 2)
      have h0 : Tendsto (fun n =>
          Real.sqrt (B ^ 2 * (volume (ball5 \ Metric.closedBall 0 (rIn n))).toReal))
          atTop (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h1
      rwa [Real.sqrt_zero] at h0
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm_t
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_def, Lp.norm_def, eLpNorm_congr_ae (hwm n).coeFn_toLp]
    exact ENNReal.ofReal_toReal (hwm n).eLpNorm_lt_top.ne
  refine ⟨hpsi_mem, hdpsi_mem,
    fun i φ hφ => ibp_c1_test i ((psi_smooth μ).of_le (WithTop.coe_le_coe.mpr le_top)) hφ, u,
      hu_test, ?_, fun i => ?_⟩
  · refine hshell_l2 (fun n x => u n x - psi μ x) (2 * μ ^ 5 * M1) (by positivity)
      (fun n => (test_memLp (hu_test n) 2).sub hpsi_mem)
      (fun n x _ hle => by simp [u, hcut_one n x hle])
      (fun n x hx => ?_)
    have hnx : ‖x‖ < 1 := by simpa [ball5] using hx
    have hcb := stepClamp_bounds (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))
    have h1 : |u n x - psi μ x| = (1 - cut n x) * |psi μ x| := by
      change |cut n x * psi μ x - psi μ x| = _
      rw [show cut n x * psi μ x - psi μ x = -(1 - cut n x) * psi μ x by ring,
        abs_mul, abs_neg, abs_of_nonneg (by linarith [hcb.2])]
    rw [h1]
    calc (1 - cut n x) * |psi μ x|
        ≤ 1 * (2 * μ ^ 5 * M1 * (1 - ‖x‖)) :=
          mul_le_mul (by linarith [hcb.1]) (hpsi_lip x hx) (abs_nonneg _) zero_le_one
      _ ≤ 2 * μ ^ 5 * M1 := by
          rw [one_mul]; exact mul_le_of_le_one_right (by positivity) (by linarith [norm_nonneg x])
  · let Bg : ℝ := 8 * Mc * μ ^ 5 * M1 + 2 * μ ^ 5 * M1
    refine hshell_l2 (fun n x => partialDeriv i (u n) x - partialDeriv i (psi μ) x) Bg
      (by positivity)
      (fun n => (test_memLp (test_hasCompactSupport_partialDeriv i (hu_test n)) 2).sub
        (hdpsi_mem i))
      (fun n x hx hle => ?_) (fun n x hx => ?_)
    · by_cases hlt : ‖x‖ < rIn n
      · have hev : u n =ᶠ[nhds x] psi μ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hlt : x ∈ Metric.ball 0 (rIn
            n))]
            with y hy
          have hny : ‖y‖ < rIn n := by simpa using hy
          simp [u, hcut_one n y hny.le]
        simp [partialDeriv, hev.fderiv_eq]
      · have heq_r : ‖x‖ = rIn n := le_antisymm hle (le_of_not_gt hlt)
        have hcut_sm : ContDiff ℝ (⊤ : ℕ∞) (cut n) :=
          stepClamp_smooth.comp (contDiff_const.mul (contDiff_norm_sq_eucl5.sub contDiff_const))
        have hpd : partialDeriv i (u n) x =
            partialDeriv i (cut n) x * psi μ x + cut n x * partialDeriv i (psi μ) x := by
          have hd1 := (hcut_sm.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
            one_ne_zero x |>.hasFDerivAt
          have hd2 := ((psi_smooth μ).of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤
            (⊤ : ℕ∞))).differentiable
            one_ne_zero x |>.hasFDerivAt
          have hdm : HasFDerivAt (u n) _ x := hd1.mul hd2
          rw [partialDeriv, hdm.fderiv]
          simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]; ring
        have hd0 : deriv stepClamp 0 = 0 := by
          have hev : stepClamp =ᶠ[nhds (0 : ℝ)] (fun _ => (1 : ℝ)) := by
            filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
            by_cases hs0 : s ≤ 0
            · exact stepClamp_one hs0
            · let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
              change (if s ≤ 0 then (1 : ℝ) else b s) = 1
              rw [if_neg hs0]
              exact b.one_of_mem_closedBall (by
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
                  abs_of_pos (lt_of_not_ge hs0)]
                exact le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
        rw [hpd, hcut_pd, heq_r, sub_self, mul_zero, hd0, zero_mul, zero_mul, zero_add,
          hcut_one n x hle, one_mul, sub_self]
    · have hnx : ‖x‖ < 1 := by simpa [ball5] using hx
      have hcut_sm : ContDiff ℝ (⊤ : ℕ∞) (cut n) :=
        stepClamp_smooth.comp (contDiff_const.mul (contDiff_norm_sq_eucl5.sub contDiff_const))
      have hpd : partialDeriv i (u n) x =
          partialDeriv i (cut n) x * psi μ x + cut n x * partialDeriv i (psi μ) x := by
        have hd1 := (hcut_sm.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero x |>.hasFDerivAt
        have hd2 := ((psi_smooth μ).of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤
          (⊤ : ℕ∞))).differentiable
          one_ne_zero x |>.hasFDerivAt
        have hdm : HasFDerivAt (u n) _ x := hd1.mul hd2
        rw [partialDeriv, hdm.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]; ring
      rw [hpd]
      by_cases hxr : ‖x‖ ≤ rIn n
      · have h0 : partialDeriv i (cut n) x * psi μ x + cut n x * partialDeriv i (psi μ) x -
            partialDeriv i (psi μ) x = partialDeriv i (cut n) x * psi μ x := by
          rw [hcut_one n x hxr, one_mul, add_sub_cancel_right]
        rw [h0]
        have hd0 : deriv stepClamp (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2)) = 0 := by
          have hr_nn : 0 ≤ rIn n := by
            dsimp [rIn]; rw [sub_nonneg, div_le_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have harg_le : ((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2) < 1 / 4 := by
            have : ‖x‖ ^ 2 - (rIn n) ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
            have : ((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) this
            linarith
          have hev : stepClamp =ᶠ[nhds (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))]
              (fun _ => (1 : ℝ)) := by
            filter_upwards [isOpen_Iio.mem_nhds harg_le] with s (hs : s < 1 / 4)
            by_cases hs0 : s ≤ 0
            · exact stepClamp_one hs0
            · let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
              change (if s ≤ 0 then (1 : ℝ) else b s) = 1
              rw [if_neg hs0]
              exact b.one_of_mem_closedBall (by
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
                  abs_of_pos (lt_of_not_ge hs0)]
                exact hs.le)
          rw [hev.deriv_eq, deriv_const]
        rw [hcut_pd, hd0, zero_mul, zero_mul, abs_zero]
        positivity
      · have hgt : rIn n < ‖x‖ := lt_of_not_ge hxr
        have h1mr : 1 - ‖x‖ ≤ 2 / ((n : ℝ) + 4) := by dsimp [rIn] at hgt; linarith
        have hNp : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        have ht1 : |partialDeriv i (cut n) x * psi μ x| ≤ 8 * Mc * μ ^ 5 * M1 := by
          rw [abs_mul, hcut_pd, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 *
            ((n : ℝ) + 4))]
          have hxi : |x i| ≤ 1 := (norm_coord_le_eucl5 x i).trans hnx.le
          have hcp : |deriv stepClamp (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))| *
              (2 * ((n : ℝ) + 4) * |x i|) ≤ Mc * (2 * ((n : ℝ) + 4)) :=
            mul_le_mul (hMc _) (mul_le_of_le_one_right (by positivity) hxi)
              (by positivity) hMc_nn
          have hpl : |psi μ x| ≤ 2 * μ ^ 5 * M1 * (2 / ((n : ℝ) + 4)) :=
            (hpsi_lip x hx).trans (mul_le_mul_of_nonneg_left h1mr (by positivity))
          calc _ ≤ (Mc * (2 * ((n : ℝ) + 4))) * (2 * μ ^ 5 * M1 * (2 / ((n : ℝ) + 4))) :=
                mul_le_mul hcp hpl (abs_nonneg _) (by positivity)
            _ = 8 * Mc * μ ^ 5 * M1 := by field_simp; ring
        have ht2 : |(cut n x - 1) * partialDeriv i (psi μ) x| ≤ 2 * μ ^ 5 * M1 := by
          have hcb := stepClamp_bounds (((n : ℝ) + 4) * (‖x‖ ^ 2 - (rIn n) ^ 2))
          rw [abs_mul, show |cut n x - 1| = 1 - cut n x by
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hcb.2])]]
          have hpd_bd : |partialDeriv i (psi μ) x| ≤ 2 * μ ^ 5 * M1 := by
            rw [partialDeriv_psi, abs_mul, abs_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hμ 5)]
            have hs_in : μ ^ 2 * ‖x‖ ^ 2 ∈ Icc (0 : ℝ) (μ ^ 2) :=
              ⟨by positivity, mul_le_of_le_one_right (sq_nonneg μ)
                (by nlinarith [norm_nonneg x])⟩
            have hxi : |x i| ≤ 1 := (norm_coord_le_eucl5 x i).trans hnx.le
            calc 2 * μ ^ 5 * |radH1 (μ ^ 2 * ‖x‖ ^ 2)| * |x i|
                ≤ 2 * μ ^ 5 * M1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hM1 _ hs_in) (by positivity))
                    hxi (abs_nonneg _) (by positivity)
              _ = 2 * μ ^ 5 * M1 := mul_one _
          calc (1 - cut n x) * |partialDeriv i (psi μ) x|
              ≤ 1 * (2 * μ ^ 5 * M1) :=
                mul_le_mul (by linarith [hcb.1]) hpd_bd (abs_nonneg _) zero_le_one
            _ = 2 * μ ^ 5 * M1 := one_mul _
        have hrew : partialDeriv i (cut n) x * psi μ x + cut n x * partialDeriv i (psi μ) x -
            partialDeriv i (psi μ) x =
            partialDeriv i (cut n) x * psi μ x + (cut n x - 1) * partialDeriv i (psi μ) x := by
          ring
        rw [hrew]
        exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private theorem radEig1D_L2_sq (j : ℕ) :
    let μ : ℝ := muRoot j
    ∫ r in Ioo (0 : ℝ) 1, (radEig1D μ r) ^ 2 = μ ^ 4 / (2 * (1 + μ ^ 2)) := by
  intro μ
  have hμ : 0 < μ := muRoot_pos j
  let F : ℝ → ℝ := fun r =>
    (1 / 2) * μ ^ 2 * r + (1 / 4) * μ * Real.sin (2 * μ * r) - (Real.sin (μ * r)) ^ 2 / r
  have hF_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F ((radEig1D μ r) ^ 2) r := by
    intro r (hr : 0 < r)
    have h1 : HasDerivAt (fun s => (1 / 2) * μ ^ 2 * s) ((1 / 2) * μ ^ 2 * 1) r :=
      (hasDerivAt_id r).const_mul _
    have h2 : HasDerivAt (fun s => (1 / 4) * μ * Real.sin (2 * μ * s))
        ((1 / 4) * μ * (Real.cos (2 * μ * r) * (2 * μ * 1))) r :=
      (Real.hasDerivAt_sin (2 * μ * r) |>.comp r ((hasDerivAt_id r).const_mul (2 * μ))).const_mul _
    have hsin : HasDerivAt (fun s => (Real.sin (μ * s)) ^ 2)
        (2 * Real.sin (μ * r) ^ 1 * (Real.cos (μ * r) * (μ * 1))) r :=
      ((Real.hasDerivAt_sin (μ * r)).comp r ((hasDerivAt_id r).const_mul μ)).pow 2
    have h3 := hsin.div (hasDerivAt_id r) hr.ne'
    have htot := (h1.add h2).sub h3
    refine htot.congr_deriv ?_
    unfold radEig1D
    have hc2 : Real.cos (2 * μ * r) = 2 * Real.cos (μ * r) ^ 2 - 1 := by
      rw [show 2 * μ * r = 2 * (μ * r) by ring, Real.cos_two_mul]
    rw [hc2]
    have hrne : r ≠ 0 := hr.ne'
    dsimp only [id]
    field_simp
    ring
  have hF_zero : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ => (1 / 2) * μ ^ 2 * r + (1 / 4) * μ * Real.sin (2 * μ * r))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun r : ℝ => (1 / 2) * μ ^ 2 * r + (1 / 4) * μ * Real.sin (2 * μ *
        r)) :=
        (continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => (Real.sin (μ * r)) ^ 2 / r)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine squeeze_zero' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => by positivity)
        (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) =>
          show (Real.sin (μ * r)) ^ 2 / r ≤ μ ^ 2 * r by
            have hs : |Real.sin (μ * r)| ≤ μ * r := by
              have := Real.abs_sin_le_abs (x := μ * r)
              rwa [abs_of_pos (mul_pos hμ hr)] at this
            have hsq : (Real.sin (μ * r)) ^ 2 ≤ (μ * r) ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (μ * r))]) hs
            rw [div_le_iff₀ hr]; nlinarith)
        (by
          have hc : Continuous (fun r : ℝ => μ ^ 2 * r) := continuous_const.mul continuous_id
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    simpa [F] using h1.sub h2
  have hF_one : Tendsto F (nhdsWithin 1 (Iio 1)) (nhds (F 1)) := by
    exact (hF_deriv 1 (mem_Ioi.mpr zero_lt_one)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hint : IntegrableOn (fun r => (radEig1D μ r) ^ 2) (Ioo (0 : ℝ) 1) volume := by
    have heq : EqOn (fun r => (radEig1D μ r) ^ 2)
        (fun r => (-μ ^ 3 * radH (μ ^ 2 * r ^ 2) * r ^ 2) ^ 2) (Ioo 0 1) := fun r hr => by
      dsimp only
      rw [radH_sq_eq_radEig1D hμ hr.1, div_mul_cancel₀ _ (pow_ne_zero 2 hr.1.ne')]
    refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioo
    have hc : Continuous (fun r : ℝ => (-μ ^ 3 * radH (μ ^ 2 * r ^ 2) * r ^ 2) ^ 2) :=
      ((continuous_const.mul ((contDiff_radHG 0).continuous.comp
        (continuous_const.mul (continuous_pow 2)))).mul (continuous_pow 2)).pow 2
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hftc : ∫ r in (0 : ℝ)..1, (radEig1D μ r) ^ 2 = F 1 - 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun r hr => hF_deriv r hr.1) (intervalIntegrable_iff_integrableOn_Ioo_of_le
        zero_le_one |>.mpr hint) hF_zero hF_one
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero] at hftc
  rw [hftc]
  have hsin : Real.sin μ = μ * Real.cos μ := muRoot_sin j
  have hpyth : (1 + μ ^ 2) * Real.cos μ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq μ
    rw [hsin] at this; linarith
  have hs2 : Real.sin (2 * μ) = 2 * μ * Real.cos μ ^ 2 := by
    rw [Real.sin_two_mul, hsin]; ring
  dsimp only [F]
  rw [mul_one, mul_one, mul_one, div_one, hs2, hsin]
  have h1p : (2 : ℝ) * (1 + μ ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff h1p]
  calc ((1 / 2) * μ ^ 2 + (1 / 4) * μ * (2 * μ * Real.cos μ ^ 2) - (μ * Real.cos μ) ^ 2) *
        (2 * (1 + μ ^ 2))
      = μ ^ 2 * ((1 + μ ^ 2) - (1 + μ ^ 2) * Real.cos μ ^ 2) := by ring
    _ = μ ^ 2 * ((1 + μ ^ 2) - 1) := by rw [hpyth]
    _ = μ ^ 4 := by ring
    _ = _ := by ring

private theorem psi_L2_sq (j : ℕ) :
    let μ : ℝ := muRoot j
    ∫ x in ball5, (psi μ x) ^ 2 = c5 * μ ^ 4 / (2 * (1 + μ ^ 2)) := by
  intro μ
  have hμ : 0 < μ := muRoot_pos j
  let F : ℝ → ℝ := fun r => (-μ ^ 3 * radH (μ ^ 2 * r ^ 2)) ^ 2
  have hFm : Measurable F :=
    ((continuous_const.mul ((contDiff_radHG 0).continuous.comp
      (continuous_const.mul (continuous_pow 2)))).pow 2).measurable
  change ∫ x in ball5, F ‖x‖ = _
  rw [integral_radial F hFm]
  have hcongr : ∫ r in Ioo (0 : ℝ) 1, F r * r ^ 4 = ∫ r in Ioo (0 : ℝ) 1, (radEig1D μ r) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only [F]
    rw [radH_sq_eq_radEig1D hμ hr.1]
    have hne : r ≠ 0 := hr.1.ne'
    field_simp
  rw [hcongr, radEig1D_L2_sq j, mul_div_assoc]

private noncomputable def normPsi (j : ℕ) : ℝ :=
  Real.sqrt (c5 * (muRoot j) ^ 4 / (2 * (1 + (muRoot j) ^ 2)))

private theorem normPsi_pos (j : ℕ) : 0 < normPsi j := by
  unfold normPsi
  have := c5_pos; have := muRoot_pos j
  positivity

private theorem normPsi_le (j : ℕ) : normPsi j ≤ Real.sqrt (c5 / 2) * muRoot j := by
  have hμ : 0 < muRoot j := muRoot_pos j
  have hc : 0 < c5 := c5_pos
  unfold normPsi
  rw [← Real.sqrt_sq hμ.le, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by positivity)]
  rw [Real.sqrt_sq hμ.le]
  linarith [mul_pos hc (sq_pos_of_pos hμ)]

private noncomputable def phi (j : ℕ) (x : Eucl 5) : ℝ :=
  (normPsi j)⁻¹ * psi (muRoot j) x

private theorem phi_mem_H01 (j : ℕ) :
    IsH01WithGrad ball5 (phi j) (fun i x => (normPsi j)⁻¹ * partialDeriv i (psi (muRoot j)) x) :=
      by
  have hp := psi_mem_H01 j
  obtain ⟨hv, hg, hibp, u, hu, hvu, hgu⟩ := hp
  let c : ℝ := (normPsi j)⁻¹
  refine ⟨hv.const_mul c, fun i => (hg i).const_mul c, fun i φ hφ => ?_,
    fun n => c • u n, fun n => isTest_smul c (hu n), ?_, fun i => ?_⟩
  · have heq1 : (fun x => phi j x * partialDeriv i φ x) =
        fun x => c * (psi (muRoot j) x * partialDeriv i φ x) := by ext x; simp [phi, c, mul_assoc]
    have heq2 : (fun x => c * partialDeriv i (psi (muRoot j)) x * φ x) =
        fun x => c * (partialDeriv i (psi (muRoot j)) x * φ x) := by ext x; ring
    rw [heq1, heq2, integral_const_mul, integral_const_mul, hibp i φ hφ, mul_neg]
  · have heq : ∀ n, eLpNorm (fun x => (c • u n) x - phi j x) 2 muB =
        ENNReal.ofReal |c| * eLpNorm (fun x => u n x - psi (muRoot j) x) 2 muB := fun n => by
      have : (fun x => (c • u n) x - phi j x) = fun x => c • (u n x - psi (muRoot j) x) := by
        ext x; simp [phi, c, mul_sub]
      rw [this]
      exact (eLpNorm_const_smul (p := 2) (μ := muB) c (fun x => u n x - psi (muRoot j) x)).trans
        (by rw [Real.enorm_eq_ofReal_abs])
    have h0 : Tendsto (fun n => ENNReal.ofReal |c| *
        eLpNorm (fun x => u n x - psi (muRoot j) x) 2 muB) atTop (nhds (ENNReal.ofReal |c| * 0)) :=
      ENNReal.Tendsto.const_mul hvu (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    exact h0.congr fun n => (heq n).symm
  · have heq : ∀ n, eLpNorm
        (fun x => partialDeriv i (c • u n) x - c * partialDeriv i (psi (muRoot j)) x) 2 muB =
        ENNReal.ofReal |c| *
          eLpNorm (fun x => partialDeriv i (u n) x - partialDeriv i (psi (muRoot j)) x) 2 muB :=
      fun n => by
        have : (fun x => partialDeriv i (c • u n) x - c * partialDeriv i (psi (muRoot j)) x) =
            fun x => c • (partialDeriv i (u n) x - partialDeriv i (psi (muRoot j)) x) := by
          ext x
          rw [partialDeriv_smul c i (((hu n).1.of_le
            (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x)]
          simp [mul_sub]
        rw [this]
        exact (eLpNorm_const_smul (p := 2) (μ := muB) c
          (fun x => partialDeriv i (u n) x - partialDeriv i (psi (muRoot j)) x)).trans
          (by rw [Real.enorm_eq_ofReal_abs])
    have h0 : Tendsto (fun n => ENNReal.ofReal |c| *
        eLpNorm (fun x => partialDeriv i (u n) x - partialDeriv i (psi (muRoot j)) x) 2 muB)
        atTop (nhds (ENNReal.ofReal |c| * 0)) :=
      ENNReal.Tendsto.const_mul (hgu i) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h0
    exact h0.congr fun n => (heq n).symm

private noncomputable def phiLp (j : ℕ) : L2B :=
  (phi_mem_H01 j).1.toLp (phi j)

private theorem phi_L2_sq (j : ℕ) : ∫ x in ball5, (phi j x) ^ 2 = 1 := by
  have heq : (fun x => (phi j x) ^ 2) = fun x => (normPsi j)⁻¹ ^ 2 * (psi (muRoot j) x) ^ 2 := by
    ext x; simp [phi]; ring
  rw [heq, integral_const_mul, psi_L2_sq j, inv_pow, normPsi,
    Real.sq_sqrt (by have := c5_pos; have := muRoot_pos j; positivity),
    inv_mul_cancel₀ (by have := c5_pos; have := muRoot_pos j; positivity)]

private theorem phiLp_norm (j : ℕ) : ‖phiLp j‖ = 1 := by
  have hsq : ‖phiLp j‖ ^ 2 = 1 := by
    rw [phiLp, l2b_norm_sq (phi_mem_H01 j).1, phi_L2_sq j]
  nlinarith [norm_nonneg (phiLp j)]

private theorem phiLp_eig (j : ℕ) :
    dirichletT (phiLp j) = ((muRoot j) ^ 2)⁻¹ • phiLp j := by
  refine dirichletT_eig_of_weak (muRoot_pos j) (phi_mem_H01 j) fun φ hφ => ?_
  have hw := psi_weak_test (muRoot j) hφ
  have hl : (∑ i : Fin 5, ∫ x in ball5,
      (normPsi j)⁻¹ * partialDeriv i (psi (muRoot j)) x * partialDeriv i φ x) =
      (normPsi j)⁻¹ * ∑ i : Fin 5,
        ∫ x in ball5, partialDeriv i (psi (muRoot j)) x * partialDeriv i φ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]; exact integral_const_mul _ _
  have hr : ∫ x in ball5, phi j x * φ x =
      (normPsi j)⁻¹ * ∫ x in ball5, psi (muRoot j) x * φ x := by
    unfold phi; simp_rw [mul_assoc]; exact integral_const_mul _ _
  rw [hl, hr, hw]; ring

private theorem phiLp_orthonormal : Orthonormal ℝ phiLp := by
  rw [orthonormal_iff_ite]
  intro j k
  by_cases hjk : j = k
  · subst hjk; simp [phiLp_norm j]
  · simp only [hjk, if_false]
    have hne : ((muRoot j) ^ 2)⁻¹ ≠ ((muRoot k) ^ 2)⁻¹ := fun heq => by
      have hsq : (muRoot j) ^ 2 = (muRoot k) ^ 2 := inv_injective heq
      have hm : muRoot j = muRoot k := by
        nlinarith [muRoot_pos j, muRoot_pos k]
      exact hjk (muRoot_strictMono.injective hm)
    exact dirichletT_symm.orthogonalFamily_eigenspaces hne
      ⟨phiLp j, Module.End.mem_eigenspace_iff.mpr (phiLp_eig j)⟩
      ⟨phiLp k, Module.End.mem_eigenspace_iff.mpr (phiLp_eig k)⟩

private noncomputable def cL6 : ℝ :=
  (3 / (10 * Real.sqrt (c5 / 2))) * volB ^ ((1 : ℝ) / 6)

private theorem cL6_pos : 0 < cL6 := by
  unfold cL6; have := c5_pos; have := volB_pos; positivity

private theorem phi_L6_lower (j : ℕ) :
    let s : ℝ := (muRoot j) ^ ((1 : ℝ) / 12)
    ENNReal.ofReal (cL6 * s ^ 14) ≤ eLpNorm (phi j) (ENNReal.ofReal 6) muB := by
  intro s
  let μ : ℝ := muRoot j
  have hμ : 0 < μ := muRoot_pos j
  have hμ1 : 1 < μ := lt_trans (by norm_num : (1 : ℝ) < 3) (muRoot_gt_three j)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hμ _
  have hs12 : s ^ 12 = μ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]
    norm_num
  let a0 : ℝ := 3 / (10 * Real.sqrt (c5 / 2))
  have ha0 : 0 < a0 := by dsimp [a0]; have := c5_pos; positivity
  let B : Set (Eucl 5) := Metric.ball 0 (1 / μ)
  have hB_sub : B ⊆ ball5 := Metric.ball_subset_ball (div_le_one_of_le₀ hμ1.le hμ.le)
  have hpt : ∀ x ∈ B, a0 * μ ^ 2 ≤ |phi j x| := fun x hx => by
    have hnx : ‖x‖ < 1 / μ := by simpa [B] using hx
    have hmx : μ * ‖x‖ ≤ 1 := by
      have := mul_lt_mul_of_pos_left hnx hμ
      rw [mul_one_div_cancel hμ.ne'] at this; exact this.le
    have hrh : (3 : ℝ) / 10 ≤ radH (μ ^ 2 * ‖x‖ ^ 2) :=
      radH_ge_three_tenths (by positivity)
        (by
          rw [show μ ^ 2 * ‖x‖ ^ 2 = (μ * ‖x‖) ^ 2 by ring]
          exact pow_le_one₀ (by positivity) hmx)
    have hpsi_ge : (3 : ℝ) / 10 * μ ^ 3 ≤ |psi μ x| := by
      unfold psi
      rw [abs_mul, abs_neg, abs_of_pos (pow_pos hμ 3),
        abs_of_pos (lt_of_lt_of_le (by norm_num) hrh), mul_comm]
      exact mul_le_mul_of_nonneg_left hrh (pow_nonneg hμ.le 3)
    have hinv_ge : (Real.sqrt (c5 / 2) * μ)⁻¹ ≤ (normPsi j)⁻¹ :=
      inv_anti₀ (normPsi_pos j) (normPsi_le j)
    unfold phi
    rw [abs_mul, abs_of_pos (inv_pos.mpr (normPsi_pos j))]
    calc a0 * μ ^ 2 = (Real.sqrt (c5 / 2) * μ)⁻¹ * ((3 / 10) * μ ^ 3) := by
          dsimp [a0]; have := (Real.sqrt_pos.mpr (half_pos c5_pos)).ne'; field_simp
      _ ≤ (normPsi j)⁻¹ * |psi μ x| :=
          mul_le_mul hinv_ge hpsi_ge (by positivity) (inv_nonneg.mpr (normPsi_pos j).le)
  have hlin : ENNReal.ofReal ((cL6 * s ^ 14) ^ 6) ≤
      ∫⁻ x, (‖phi j x‖ₑ) ^ (6 : ℝ) ∂muB := by
    have hsub : ∫⁻ x in B, ENNReal.ofReal ((a0 * μ ^ 2) ^ 6) ≤
        ∫⁻ x, (‖phi j x‖ₑ) ^ (6 : ℝ) ∂muB := by
      calc ∫⁻ x in B, ENNReal.ofReal ((a0 * μ ^ 2) ^ 6)
          ≤ ∫⁻ x in B, (‖phi j x‖ₑ) ^ (6 : ℝ) :=
            setLIntegral_mono' measurableSet_ball fun x hx => by
              rw [Real.enorm_eq_ofReal_abs,
                show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (abs_nonneg _) 6]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hpt x hx) 6)
        _ ≤ ∫⁻ x, (‖phi j x‖ₑ) ^ (6 : ℝ) ∂muB :=
            lintegral_mono' (Measure.restrict_mono hB_sub le_rfl) le_rfl
    refine le_trans ?_ hsub
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      volume_ball5_radius (1 / μ) (by positivity),
      mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hv6 : (volB ^ ((1 : ℝ) / 6)) ^ 6 = volB := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul volB_pos.le]; norm_num
    have hs84 : s ^ 84 = μ ^ 7 := by
      rw [show 84 = 12 * 7 by norm_num, pow_mul, hs12]
    have hceq : cL6 = a0 * volB ^ ((1 : ℝ) / 6) := rfl
    rw [mul_comm (s ^ 14) cL6, hceq, mul_pow, mul_pow, hv6, ← pow_mul,
      show 14 * 6 = 84 by norm_num, hs84]
    field_simp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp : ENNReal.ofReal 6 ≠ 0)
    ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]
  have h1 := ENNReal.rpow_le_rpow hlin (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have h2 : (ENNReal.ofReal ((cL6 * s ^ 14) ^ 6)) ^ ((1 : ℝ) / 6) =
      ENNReal.ofReal (cL6 * s ^ 14) := by
    refine (ENNReal.ofReal_rpow_of_nonneg (x := (cL6 * s ^ 14) ^ 6) (p := (1 : ℝ) / 6)
      (by positivity) (by positivity)).trans ?_
    congr 1
    have hc6 : 0 < cL6 := cL6_pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h2] at h1
  simpa only [one_div] using h1

private noncomputable def p0Fn (x : Eucl 5) : ℝ := -psi (muRoot 0) x

private theorem p0Fn_pos {x : Eucl 5} (hx : x ∈ ball5) : 0 < p0Fn x := by
  have hnx : ‖x‖ < 1 := by simpa [ball5] using hx
  have hμ : 0 < muRoot 0 := muRoot_pos 0
  unfold p0Fn psi
  rw [neg_mul, neg_neg]
  exact mul_pos (pow_pos hμ 3) (radH_pos_below_muRoot0 (by positivity)
    (mul_lt_of_lt_one_right (sq_pos_of_pos hμ) (by nlinarith [norm_nonneg x])))

private theorem p0Fn_smooth : ContDiff ℝ (⊤ : ℕ∞) p0Fn := (psi_smooth (muRoot 0)).neg

open Classical in
private theorem jacobi_test {u : Eucl 5 → ℝ} (hu : IsTestFunction ball5 u) :
    let q : Eucl 5 → ℝ := fun x => if x ∈ ball5 then u x / p0Fn x else 0
    (∑ i : Fin 5, ∫ x in ball5, (partialDeriv i u x) ^ 2) =
      (muRoot 0) ^ 2 * (∫ x in ball5, (u x) ^ 2) +
        ∑ i : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i q x) ^ 2 := by
  intro q
  have hq_test : IsTestFunction ball5 q := by
    have hsm : ContDiff ℝ (⊤ : ℕ∞) q := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ ball5
      · have hev : q =ᶠ[nhds x] fun y => u y / p0Fn y := by
          filter_upwards [(Metric.isOpen_ball : IsOpen ball5).mem_nhds hx] with y (hy : y ∈ ball5)
          dsimp only [q]; rw [if_pos hy]
        exact (hu.1.contDiffAt.div p0Fn_smooth.contDiffAt (p0Fn_pos hx).ne').congr_of_eventuallyEq
          hev
      · have hev : q =ᶠ[nhds x] 0 := by
          filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds
            (fun hm => hx (hu.2.2 hm))] with y hy
          have huy : u y = 0 := image_eq_zero_of_notMem_tsupport hy
          by_cases hyb : y ∈ ball5 <;> simp [q, hyb, huy]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hts : tsupport q ⊆ tsupport u :=
      closure_minimal (fun x hx => subset_tsupport u fun hu0 => hx (by simp [q, hu0]))
        (isClosed_tsupport u)
    exact ⟨hsm, HasCompactSupport.of_support_subset_isCompact hu.2.1
      ((subset_tsupport q).trans hts), hts.trans hu.2.2⟩
  let φ : Eucl 5 → ℝ := fun x => p0Fn x * (q x) ^ 2
  have hφ_test : IsTestFunction ball5 φ := by
    have hts : tsupport φ ⊆ tsupport q :=
      closure_minimal (fun x hx => subset_tsupport q fun hq0 => hx (by simp [φ, hq0]))
        (isClosed_tsupport q)
    exact ⟨p0Fn_smooth.mul (hq_test.1.pow 2),
      HasCompactSupport.of_support_subset_isCompact hq_test.2.1
        ((subset_tsupport φ).trans hts), hts.trans hq_test.2.2⟩
  have hpt : ∀ (i : Fin 5), ∀ x ∈ ball5,
      (partialDeriv i u x) ^ 2 =
        partialDeriv i p0Fn x * partialDeriv i φ x +
          (p0Fn x) ^ 2 * (partialDeriv i q x) ^ 2 := fun i x hx => by
    have hev_u : u =ᶠ[nhds x] fun y => p0Fn y * q y := by
      filter_upwards [(Metric.isOpen_ball : IsOpen ball5).mem_nhds hx] with y (hy : y ∈ ball5)
      dsimp only [q]; rw [if_pos hy]
      exact (mul_div_cancel₀ _ (p0Fn_pos hy).ne').symm
    have hdp := ((p0Fn_smooth.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero x).hasFDerivAt
    have hdq := ((hq_test.1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
      one_ne_zero x).hasFDerivAt
    have hdu_eq : partialDeriv i u x =
        partialDeriv i p0Fn x * q x + p0Fn x * partialDeriv i q x := by
      have hdm : HasFDerivAt (fun y => p0Fn y * q y) _ x := hdp.mul hdq
      rw [partialDeriv, hev_u.fderiv_eq, hdm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]; ring
    have hdφ_eq : partialDeriv i φ x =
        partialDeriv i p0Fn x * (q x) ^ 2 + p0Fn x * (2 * q x * partialDeriv i q x) := by
      have hdq2 : HasFDerivAt (fun y => (q y) ^ 2) ((2 * q x) • fderiv ℝ q x) x := by
        simpa [pow_one, smul_eq_mul] using hdq.pow 2
      have hdm : HasFDerivAt φ _ x := hdp.mul hdq2
      rw [partialDeriv, hdm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
      ring
    rw [hdu_eq, hdφ_eq]; ring
  have hint_each : ∀ i : Fin 5, ∫ x in ball5, (partialDeriv i u x) ^ 2 =
      (∫ x in ball5, partialDeriv i p0Fn x * partialDeriv i φ x) +
        ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i q x) ^ 2 := fun i => by
    have hdφ := test_hasCompactSupport_partialDeriv i hφ_test
    have hdq := test_hasCompactSupport_partialDeriv i hq_test
    have hi1 : IntegrableOn (fun x => partialDeriv i p0Fn x * partialDeriv i φ x) ball5 volume :=
      (((contDiff_partialDeriv i (k :=
        (0 : ℕ∞)) (p0Fn_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).continuous.mul
        hdφ.1.continuous).integrable_of_hasCompactSupport hdφ.2.1.mul_left).restrict
    have hi2 : IntegrableOn (fun x => (p0Fn x) ^ 2 * (partialDeriv i q x) ^ 2) ball5 volume :=
      (((p0Fn_smooth.continuous.pow 2).mul (hdq.1.continuous.pow
        2)).integrable_of_hasCompactSupport
        ((hdq.2.1.comp_left (zero_pow two_ne_zero)).mul_left)).restrict
    rw [setIntegral_congr_fun ball5_meas (hpt i), integral_add hi1 hi2]
  simp_rw [hint_each, Finset.sum_add_distrib]
  congr 1
  have hdp_neg : ∀ i x, partialDeriv i p0Fn x = -partialDeriv i (psi (muRoot 0)) x := fun i x => by
    have hp0e : p0Fn = -psi (muRoot 0) := rfl
    rw [partialDeriv, partialDeriv, hp0e, fderiv_neg]; simp
  simp_rw [hdp_neg, neg_mul]
  have hneg_sum : (∑ i : Fin 5, ∫ x in ball5, -(partialDeriv i (psi (muRoot 0)) x *
      partialDeriv i φ x)) = -(∑ i : Fin 5, ∫ x in ball5,
        partialDeriv i (psi (muRoot 0)) x * partialDeriv i φ x) := by
    simp [integral_neg]
  rw [hneg_sum, psi_weak_test (muRoot 0) hφ_test, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun ball5_meas fun x hx => ?_
  have hp : p0Fn x ≠ 0 := (p0Fn_pos hx).ne'
  change -(psi (muRoot 0) x * (p0Fn x * (q x) ^ 2)) = (u x) ^ 2
  have h1 : -psi (muRoot 0) x = p0Fn x := rfl
  simp only [q, if_pos hx]
  rw [show -(psi (muRoot 0) x * (p0Fn x * (u x / p0Fn x) ^ 2)) =
    (-psi (muRoot 0) x) * p0Fn x * (u x / p0Fn x) ^ 2 by ring, h1]
  field_simp

private theorem zero_weak_grad_ae_const {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r)
    {q : Eucl 5 → ℝ} (hq : MemLp q 2 (volume.restrict (Metric.ball 0 r)))
    (hwg : ∀ (i : Fin 5) (φ : Eucl 5 → ℝ), IsTestFunction (Metric.ball 0 r) φ →
      ∫ x in Metric.ball 0 r, q x * partialDeriv i φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r')), q x = c := by
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Eucl 5) r)) :=
    ⟨by simpa using (measure_ball_lt_top (x := (0 : Eucl 5)) (r := r))⟩
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Eucl 5) r')) :=
    ⟨by simpa using (measure_ball_lt_top (x := (0 : Eucl 5)) (r := r'))⟩
  have hq_int : IntegrableOn q (Metric.ball 0 r) volume := hq.integrable one_le_two
  have hmean0 : ∀ ψ : Eucl 5 → ℝ, IsTestFunction (Metric.ball 0 r') ψ →
      ∫ x in Metric.ball 0 r', ψ x = 0 → ∫ x in Metric.ball 0 r', q x * ψ x = 0 := by
    intro ψ hψ hψ0
    let eps : ℕ → ℝ := fun n => (r - r') / (2 * ((n : ℝ) + 2))
    have heps_pos : ∀ n, 0 < eps n := fun n => div_pos (sub_pos.mpr hrr) (by positivity)
    have heps_lt : ∀ n, eps n < r - r' := fun n => by
      dsimp [eps]; rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) < r - r' := sub_pos.mpr hrr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    let bp : ∀ n, ContDiffBump (0 : Eucl 5) :=
      fun n => ⟨eps n / 2, eps n, half_pos (heps_pos n), half_lt_self (heps_pos n)⟩
    let κ : ℕ → Eucl 5 → ℝ := fun n => (bp n).normed volume
    let Q : ℕ → Eucl 5 → ℝ := fun n x => ∫ y in Metric.ball 0 r, κ n (x - y) * q y
    have hQ_const : ∀ n, ∀ x ∈ Metric.ball (0 : Eucl 5) r', Q n x = Q n 0 := fun n x hx => by
      have hκ_sm : ContDiff ℝ (⊤ : ℕ∞) (κ n) := (bp n).contDiff_normed
      obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : Eucl 5) (r + r' +
        1)).exists_bound_of_continuousOn
        (hκ_sm.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.continuousOn
      have hκ_fderiv_bd : ∀ z : Eucl 5, ‖fderiv ℝ (κ n) z‖ ≤ max Mκ 0 := fun z => by
        by_cases hz : z ∈ Metric.closedBall (0 : Eucl 5) (r + r' + 1)
        · exact (hMκ z hz).trans (le_max_left _ _)
        · have hgt : eps n < ‖z‖ := by
            have : r + r' + 1 < ‖z‖ := by simpa using hz
            linarith [heps_lt n]
          have hev : κ n =ᶠ[nhds z] 0 := by
            filter_upwards [(Metric.isClosed_closedBall (x := (0 : Eucl 5)) (ε :=
              eps n)).isOpen_compl.mem_nhds
              (by simpa using hgt)] with w hw
            exact image_eq_zero_of_notMem_tsupport (by rwa [(bp n).tsupport_normed_eq])
          rw [hev.fderiv_eq]; simp
      have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Q n (s • x)) 0 t := by
        intro t ht
        have htx : t • x ∈ Metric.ball (0 : Eucl 5) r' := by
          simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          have hnx : ‖x‖ < r' := by simpa using hx
          exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hnx
        let F : ℝ → Eucl 5 → ℝ := fun s y => κ n (s • x - y) * q y
        let F' : ℝ → Eucl 5 → ℝ := fun s y => (fderiv ℝ (κ n) (s • x - y) x) * q y
        have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume.restrict (Metric.ball (0 : Eucl 5) r))
          (F := F) (F' := F') (x₀ := t) (bound := fun y => (max Mκ 0 * ‖x‖) * |q y|)
          (s := univ) Filter.univ_mem
          (Eventually.of_forall fun s =>
            ((hκ_sm.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
              hq_int.aestronglyMeasurable))
          (by
            obtain ⟨C0, hC0⟩ :=
              (isCompact_closedBall (0 : Eucl 5) (eps n)).exists_bound_of_continuousOn
              hκ_sm.continuous.continuousOn
            refine Integrable.mono' (hq_int.norm.const_mul (max C0 0))
              ((hκ_sm.continuous.comp (continuous_const.sub
                continuous_id)).aestronglyMeasurable.mul
                hq_int.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            by_cases hy : t • x - y ∈ Metric.closedBall 0 (eps n)
            · refine le_trans ?_ (le_max_left _ _)
              have := hC0 _ hy; rwa [Real.norm_eq_abs] at this
            · have h0 : κ n (t • x - y) = 0 :=
                image_eq_zero_of_notMem_tsupport (by rwa [(bp n).tsupport_normed_eq])
              rw [h0, abs_zero]; exact le_max_right _ _)
          (((hκ_sm.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.comp
            (continuous_const.sub continuous_id) |> fun hc =>
              ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp hc)).aestronglyMeasurable.mul
                hq_int.aestronglyMeasurable)
          (ae_of_all _ fun y s _ => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact (ContinuousLinearMap.le_opNorm _ x).trans
              (mul_le_mul_of_nonneg_right (hκ_fderiv_bd _) (norm_nonneg x)))
          (hq_int.norm.const_mul _)
          (ae_of_all _ fun y s _ => by
            have h1 : HasDerivAt (fun u : ℝ => u • x - y) x s := by
              simpa using ((hasDerivAt_id s).smul_const x).sub_const y
            have h2 := ((hκ_sm.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
              one_ne_zero (s • x - y)).hasFDerivAt.comp_hasDerivAt s h1
            simpa [F, F'] using h2.mul_const (q y))
        have hint0 : ∫ y in Metric.ball (0 : Eucl 5) r, F' t y = 0 := by
          let φt : Eucl 5 → ℝ := fun y => κ n (t • x - y)
          have hφt : IsTestFunction (Metric.ball 0 r) φt := by
            have hts : tsupport φt ⊆ Metric.closedBall (t • x) (eps n) := by
              refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
              rw [Function.mem_support] at hy
              have hm : t • x - y ∈ tsupport (κ n) := subset_tsupport _ hy
              rw [(bp n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hm
              rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
            have hcb : Metric.closedBall (t • x) (eps n) ⊆ Metric.ball 0 r := fun y hy => by
              have h1 : ‖y - t • x‖ ≤ eps n := by simpa [dist_eq_norm] using hy
              have h2 : ‖t • x‖ < r' := by simpa using htx
              have h3 := norm_add_le (y - t • x) (t • x)
              rw [sub_add_cancel] at h3
              simp only [Metric.mem_ball, dist_zero_right]
              linarith [heps_lt n]
            exact ⟨hκ_sm.comp (contDiff_const.sub contDiff_id),
              HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
                ((subset_tsupport _).trans hts), hts.trans hcb⟩
          have hpd_rel : ∀ (i : Fin 5) (y : Eucl 5),
              partialDeriv i (κ n) (t • x - y) = -partialDeriv i φt y := fun i y => by
            have hd := ((hκ_sm.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
              one_ne_zero (t • x - y)).hasFDerivAt
            have hsub : HasFDerivAt (fun z : Eucl 5 => t • x - z)
                (-ContinuousLinearMap.id ℝ (Eucl 5)) y := by
              simpa using (hasFDerivAt_id y).const_sub (t • x)
            have hc := hd.comp y hsub
            change HasFDerivAt φt _ y at hc
            unfold partialDeriv; rw [hc.fderiv]; simp
          have hfeq : ∀ y : Eucl 5, F' t y =
              ∑ i : Fin 5, -(x i * (q y * partialDeriv i φt y)) := fun y => by
            dsimp only [F']
            rw [fderiv_apply_eucl5, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hpd_rel i y]; ring
          simp_rw [hfeq]
          refine (integral_finsetSum (Finset.univ : Finset (Fin 5)) (f := fun i y => -(x i *
            (q y * partialDeriv i φt y))) fun i _ =>
            ((hq.integrable_mul (test_memLp (test_hasCompactSupport_partialDeriv i hφt)
              2)).const_mul (x i)).neg).trans ?_
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [integral_neg, integral_const_mul, hwg i φt hφt, mul_zero, neg_zero]
        rw [hint0] at hhd
        exact hhd.2
      have hcont_seg : ContinuousOn (fun s : ℝ => Q n (s • x)) (Icc 0 1) :=
        fun s hs => (hderiv0 s hs).continuousAt.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Q n (s • x)) (f' := fun _ => (0 : ℝ))
        (fun s hs => hderiv0 s (by rwa [uIcc_of_le zero_le_one] at hs))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, one_smul, zero_smul] at hftc
      linarith
    let ψn : ℕ → Eucl 5 → ℝ := fun n y => ∫ x : Eucl 5, κ n (y - x) * ψ x
    have hfub : ∀ n, ∫ y in Metric.ball 0 r, q y * ψn n y = 0 := fun n => by
      have h0 : ∫ x in Metric.ball 0 r', Q n x * ψ x = 0 := by
        have hc : ∫ x in Metric.ball 0 r', Q n x * ψ x =
            ∫ x in Metric.ball 0 r', Q n 0 * ψ x :=
          setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hQ_const n x hx]
        rw [hc, integral_const_mul, hψ0, mul_zero]
      have hκ_c : Continuous (κ n) := (bp n).continuous_normed
      obtain ⟨Cκ, hCκ⟩ := (isCompact_closedBall (0 : Eucl 5) (eps n)).exists_bound_of_continuousOn
        hκ_c.continuousOn
      have hκ_bd : ∀ z : Eucl 5, |κ n z| ≤ max Cκ 0 := fun z => by
        by_cases hz : z ∈ Metric.closedBall 0 (eps n)
        · refine le_trans ?_ (le_max_left _ _); have := hCκ z hz; rwa [Real.norm_eq_abs] at this
        · have h0 : κ n z = 0 := image_eq_zero_of_notMem_tsupport
            (by rwa [(bp n).tsupport_normed_eq (μ := volume)])
          rw [h0, abs_zero]
          exact le_max_right _ _
      obtain ⟨Cψ, hCψ⟩ := (isCompact_closedBall (0 : Eucl 5) r').exists_bound_of_continuousOn
        hψ.1.continuous.continuousOn
      have hψ_bd : ∀ x : Eucl 5, |ψ x| ≤ max Cψ 0 := fun x => by
        by_cases hx : x ∈ Metric.ball 0 r'
        · refine le_trans ?_ (le_max_left _ _)
          have := hCψ x (Metric.ball_subset_closedBall hx); rwa [Real.norm_eq_abs] at this
        · rw [test_zero_of_not_mem hψ hx, abs_zero]; exact le_max_right _ _
      have hprod : Integrable (fun p : Eucl 5 × Eucl 5 => κ n (p.1 - p.2) * q p.2 * ψ p.1)
          ((volume.restrict (Metric.ball 0 r')).prod (volume.restrict (Metric.ball 0 r))) := by
        have hdom : Integrable (fun p : Eucl 5 × Eucl 5 =>
            (max Cκ 0 * max Cψ 0) * |q p.2|)
            ((volume.restrict (Metric.ball 0 r')).prod (volume.restrict (Metric.ball 0 r))) :=
          ((integrable_const (max Cκ 0 * max Cψ 0)).mul_prod hq_int.norm)
        have hmeas : AEStronglyMeasurable
            (fun p : Eucl 5 × Eucl 5 => κ n (p.1 - p.2) * q p.2 * ψ p.1)
            ((volume.restrict (Metric.ball 0 r')).prod (volume.restrict (Metric.ball 0 r))) :=
          (((hκ_c.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
            (hq_int.aestronglyMeasurable.comp_snd)).mul
              (hψ.1.continuous.comp continuous_fst).aestronglyMeasurable)
        refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |κ n (p.1 - p.2)| * |q p.2| * |ψ p.1|
            = (|κ n (p.1 - p.2)| * |ψ p.1|) * |q p.2| := by ring
          _ ≤ (max Cκ 0 * max Cψ 0) * |q p.2| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hκ_bd _) (hψ_bd _) (abs_nonneg _) (le_max_right _ _))
                (abs_nonneg _)
      have hswap := integral_integral_swap (f := fun x y => κ n (x - y) * q y * ψ x) hprod
      have hlhs : (∫ x in Metric.ball 0 r', ∫ y in Metric.ball 0 r,
          κ n (x - y) * q y * ψ x) = ∫ x in Metric.ball 0 r', Q n x * ψ x :=
        setIntegral_congr_fun measurableSet_ball fun x _ => integral_mul_const _ _
      have hrhs : (∫ y in Metric.ball 0 r, ∫ x in Metric.ball 0 r',
          κ n (x - y) * q y * ψ x) = ∫ y in Metric.ball 0 r, q y * ψn n y := by
        refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
        have h1 : (fun x : Eucl 5 => κ n (x - y) * q y * ψ x) =
            fun x => q y * (κ n (y - x) * ψ x) := by
          ext x
          have hsym : κ n (x - y) = κ n (y - x) := by
            rw [show x - y = -(y - x) by abel]; exact (bp n).normed_neg (y - x)
          rw [hsym]; ring
        simp_rw [h1, integral_const_mul]
        congr 1
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [test_zero_of_not_mem hψ hx, mul_zero]
      rw [← hrhs, ← hswap, hlhs, h0]
    have hunif : ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : Eucl 5, |ψn n y - ψ y| ≤ η := by
      intro η hη
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
        (hψ.2.1.uniformContinuous_of_continuous hψ.1.continuous) η hη
      obtain ⟨N, hN⟩ := exists_nat_gt ((r - r') / (2 * δ))
      refine ⟨N, fun n hn y => ?_⟩
      have heps_δ : eps n < δ := by
        dsimp [eps]; rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (mul_pos two_pos hδ)).mp hN
        have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        nlinarith
      have hdiff : ψn n y - ψ y = ∫ z : Eucl 5, κ n z * (ψ (y - z) - ψ y) := by
        have hsub : ψn n y = ∫ z : Eucl 5, κ n z * ψ (y - z) := by
          have := integral_sub_left_eq_self (fun x : Eucl 5 => κ n (y - x) * ψ x) volume y
          simpa [ψn] using this.symm
        have h1 : ψ y = ∫ z : Eucl 5, κ n z * ψ y := by
          rw [integral_mul_const, (bp n).integral_normed, one_mul]
        have hi1 : Integrable (fun z : Eucl 5 => κ n z * ψ (y - z)) volume :=
          (((bp n).continuous_normed.mul (hψ.1.continuous.comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
              (bp n).hasCompactSupport_normed.mul_right)
        have hi2 : Integrable (fun z : Eucl 5 => κ n z * ψ y) volume :=
          ((bp n).continuous_normed.integrable_of_hasCompactSupport
            (bp n).hasCompactSupport_normed).mul_const _
        have h1' : ψ y = ∫ z : Eucl 5, κ n z * ψ y := by
          rw [integral_mul_const, (bp n).integral_normed, one_mul]
        have hi2' : Integrable (fun z : Eucl 5 => κ n z * ψ y) volume :=
          ((bp n).continuous_normed.integrable_of_hasCompactSupport
            (bp n).hasCompactSupport_normed).mul_const (ψ y)
        conv_lhs => rw [hsub]; rhs; rw [h1']
        rw [← integral_sub hi1 hi2']
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [hdiff]
      have hint_abs : Integrable (fun z : Eucl 5 => ‖κ n z * (ψ (y - z) - ψ y)‖) volume :=
        (((bp n).continuous_normed.mul ((hψ.1.continuous.comp
          (continuous_const.sub continuous_id)).sub continuous_const)).norm
            |>.integrable_of_hasCompactSupport
              ((bp n).hasCompactSupport_normed.mul_right.norm))
      have hint_η : Integrable (fun z : Eucl 5 => κ n z * η) volume :=
        ((bp n).continuous_normed.integrable_of_hasCompactSupport
          (bp n).hasCompactSupport_normed).mul_const η
      calc |∫ z, κ n z * (ψ (y - z) - ψ y)|
          ≤ ∫ z, ‖κ n z * (ψ (y - z) - ψ y)‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => κ n z * (ψ (y - z) - ψ y))
        _ ≤ ∫ z, κ n z * η := integral_mono hint_abs hint_η fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((bp n).nonneg_normed z)]
            by_cases hz : ‖z‖ < eps n
            · refine mul_le_mul_of_nonneg_left ?_ ((bp n).nonneg_normed z)
              have hd : dist (y - z) y < δ := by
                simpa [dist_eq_norm] using hz.trans heps_δ
              simpa [Real.dist_eq] using (huc hd).le
            · have h0 : κ n z = 0 := by
                by_contra hne
                have hm : z ∈ Function.support (κ n) := hne
                rw [(bp n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
                exact hz hm
              change κ n z * |ψ (y - z) - ψ y| ≤ κ n z * η; rw [h0]; simp
        _ = η := by rw [integral_mul_const, (bp n).integral_normed, one_mul]
    have hfull : ∫ y in Metric.ball 0 r', q y * ψ y = ∫ y in Metric.ball 0 r, q y * ψ y := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy' : y ∈ Metric.ball 0 r'
      · have hyr : y ∈ Metric.ball (0 : Eucl 5) r := Metric.ball_subset_ball hrr.le hy'
        simp [hy', hyr]
      · rw [indicator_of_notMem hy']; by_cases hyr : y ∈ Metric.ball (0 : Eucl 5) r <;>
          simp [hyr, test_zero_of_not_mem hψ hy']
    rw [hfull]
    by_contra hne
    have hpos : 0 < |∫ y in Metric.ball 0 r, q y * ψ y| := abs_pos.mpr hne
    let Mq : ℝ := (∫ y in Metric.ball 0 r, |q y|) + 1
    obtain ⟨N, hN⟩ := hunif (|∫ y in Metric.ball 0 r, q y * ψ y| / (2 * Mq)) (by positivity)
    have hψN_int : IntegrableOn (fun y => q y * (ψ y - ψn N y)) (Metric.ball 0 r) volume := by
      have hψN_c : Continuous (ψn N) := by
        have hsub : ψn N = fun y => ∫ z, κ N z * ψ (y - z) := funext fun y => by
          simpa [ψn, sub_sub_cancel] using
            (integral_sub_left_eq_self (fun x : Eucl 5 => κ N (y - x) * ψ x) volume y).symm
        rw [hsub]
        obtain ⟨Cψ, hCψ⟩ := (isCompact_closedBall (0 : Eucl 5) r').exists_bound_of_continuousOn
          hψ.1.continuous.continuousOn
        exact MeasureTheory.continuous_of_dominated (F := fun y z => κ N z * ψ (y - z))
          (bound := fun z => κ N z * max Cψ 0)
          (fun y => ((bp N).continuous_normed.mul (hψ.1.continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (fun y => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((bp N).nonneg_normed z)]
            refine mul_le_mul_of_nonneg_left ?_ ((bp N).nonneg_normed z)
            by_cases hz : y - z ∈ Metric.ball 0 r'
            · refine le_trans ?_ (le_max_left _ 0)
              have := hCψ (y - z) (Metric.ball_subset_closedBall hz)
              rwa [Real.norm_eq_abs] at this
            · rw [test_zero_of_not_mem hψ hz, abs_zero]; exact le_max_right _ _)
          (((bp N).continuous_normed.integrable_of_hasCompactSupport
            (bp N).hasCompactSupport_normed).mul_const (max Cψ 0))
          (ae_of_all _ fun z =>
            continuous_const.mul (hψ.1.continuous.comp (continuous_id.sub continuous_const)))
      refine Integrable.mono'
        (hq_int.norm.mul_const (|∫ y in Metric.ball 0 r, q y * ψ y| / (2 * Mq)))
        (hq_int.aestronglyMeasurable.mul (hψ.1.continuous.sub hψN_c).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hN N le_rfl y) (abs_nonneg _)
    have heq_diff : ∫ y in Metric.ball 0 r, q y * ψ y =
        ∫ y in Metric.ball 0 r, q y * (ψ y - ψn N y) := by
      have hi_qψ : IntegrableOn (fun y => q y * ψ y) (Metric.ball 0 r) volume :=
        hq.integrable_mul ((hψ.1.continuous.memLp_of_hasCompactSupport (p := 2) hψ.2.1).restrict _)
      have hi_qψN : IntegrableOn (fun y => q y * ψn N y) (Metric.ball 0 r) volume := by
        have := hi_qψ.sub hψN_int
        refine this.congr_fun (fun y _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_ball
      have hs := integral_sub hi_qψ hi_qψN
      rw [hfub N, sub_zero] at hs
      rw [← hs]
      exact setIntegral_congr_fun measurableSet_ball fun y _ => by ring
    let η0 : ℝ := |∫ y in Metric.ball 0 r, q y * ψ y| / (2 * Mq)
    have hbd : |∫ y in Metric.ball 0 r, q y * ψ y| ≤ (∫ y in Metric.ball 0 r, |q y|) * η0 := by
      conv_lhs => rw [heq_diff]
      calc |∫ y in Metric.ball 0 r, q y * (ψ y - ψn N y)|
          ≤ ∫ y in Metric.ball 0 r, ‖q y * (ψ y - ψn N y)‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ y in Metric.ball 0 r, |q y| * η0 :=
            integral_mono hψN_int.norm (hq_int.norm.mul_const η0) fun y => by
              rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hN N le_rfl y) (abs_nonneg _)
        _ = (∫ y in Metric.ball 0 r, |q y|) * η0 := integral_mul_const _ _
    have hlt : (∫ y in Metric.ball 0 r, |q y|) * η0 ≤ |∫ y in Metric.ball 0 r, q y * ψ y| / 2 := by
      have hMq : 0 < Mq := add_pos_of_nonneg_of_pos
        (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _) zero_lt_one
      calc (∫ y in Metric.ball 0 r, |q y|) * η0
          ≤ Mq * η0 := mul_le_mul_of_nonneg_right (by dsimp [Mq]; linarith) (by positivity)
        _ = |∫ y in Metric.ball 0 r, q y * ψ y| / 2 := by
            dsimp [η0]; have := hMq.ne'
            rw [mul_div_assoc', mul_comm,
              div_eq_div_iff (mul_ne_zero two_ne_zero this) two_ne_zero]
            ring
    linarith
  let b0 : ContDiffBump (0 : Eucl 5) := ⟨r' / 4, r' / 2, by positivity, by linarith⟩
  let ψ0 : Eucl 5 → ℝ := b0.normed volume
  have hψ0_test : IsTestFunction (Metric.ball 0 r') ψ0 :=
    ⟨b0.contDiff_normed, b0.hasCompactSupport_normed, by
      rw [b0.tsupport_normed_eq]; exact Metric.closedBall_subset_ball (show r' / 2 <
        r' by linarith)⟩
  have hψ0_int : ∫ x in Metric.ball 0 r', ψ0 x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      test_zero_of_not_mem hψ0_test hx), b0.integral_normed]
  let c : ℝ := ∫ x in Metric.ball 0 r', q x * ψ0 x
  refine ⟨c, ?_⟩
  have hdiff_mem : MemLp (fun x => q x - c) 2 (volume.restrict (Metric.ball 0 r')) :=
    (hq.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrr.le) le_rfl)).sub
      (memLp_const c)
  let K : ℕ → Set (Eucl 5) := fun n => Metric.closedBall 0 (r' * (1 - 1 / ((n : ℝ) + 2)))
  have hKc : ∀ n, IsCompact (K n) := fun _ => isCompact_closedBall _ _
  have hKs : ∀ n, K n ⊆ Metric.ball 0 r' := fun n =>
    Metric.closedBall_subset_ball (mul_lt_of_lt_one_right hr'
      (sub_lt_self 1 (by positivity)))
  have hKu : (⋃ n, K n) = Metric.ball 0 r' := by
    ext x
    simp only [K, mem_iUnion, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (mul_lt_of_lt_one_right hr'
        (sub_lt_self 1 (by positivity)))
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (r' / (r' - ‖x‖))
      refine ⟨n, ?_⟩
      have h1 : 0 < r' - ‖x‖ := sub_pos.mpr hx
      have h2 : r' / ((n : ℝ) + 2) < r' - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ h1).mp hn
        nlinarith
      have : r' * (1 - 1 / ((n : ℝ) + 2)) = r' - r' / ((n : ℝ) + 2) := by ring
      linarith
  have hlp0 : hdiff_mem.toLp (fun x => q x - c) = 0 := by
    refine orthog_zero_of_dense_test Metric.isOpen_ball measure_ball_lt_top K hKc hKs hKu _
      fun φ hφc hφs hφsub => ?_
    have hφ : IsTestFunction (Metric.ball 0 r') φ := ⟨hφc, hφs, hφsub⟩
    let Iφ : ℝ := ∫ x in Metric.ball 0 r', φ x
    let ψ : Eucl 5 → ℝ := fun x => φ x - Iφ * ψ0 x
    have hψ : IsTestFunction (Metric.ball 0 r') ψ :=
      ⟨hφ.1.sub (contDiff_const.mul hψ0_test.1),
        hφ.2.1.sub hψ0_test.2.1.mul_left,
        (tsupport_sub φ (fun x => Iφ * ψ0 x)).trans
          (union_subset hφ.2.2 ((tsupport_smul_subset_right (fun _ => Iφ) ψ0).trans hψ0_test.2.2))⟩
    have hψ_m0 : ∫ x in Metric.ball 0 r', ψ x = 0 := by
      have hi1 : IntegrableOn φ (Metric.ball 0 r') volume :=
        (test_memLp hφ 2).integrable one_le_two
      have hi2 : IntegrableOn (fun x => Iφ * ψ0 x) (Metric.ball 0 r') volume :=
        ((test_memLp hψ0_test 2).integrable one_le_two).const_mul Iφ
      change ∫ x in Metric.ball 0 r', (φ x - Iφ * ψ0 x) = 0
      rw [integral_sub hi1 hi2, integral_const_mul, hψ0_int, mul_one, sub_self]
    have h0 := hmean0 ψ hψ hψ_m0
    have hcongr : ∫ x in Metric.ball 0 r',
        ((hdiff_mem.toLp (fun x => q x - c) : Eucl 5 → ℝ) x) * φ x =
        ∫ x in Metric.ball 0 r', (q x - c) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hdiff_mem.coeFn_toLp] with x hx
      rw [hx]
    rw [hcongr]
    have hqr : MemLp q 2 (volume.restrict (Metric.ball 0 r')) :=
      hq.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hrr.le) le_rfl)
    have h1 : IntegrableOn (fun x => q x * φ x) (Metric.ball 0 r') volume :=
      hqr.integrable_mul (test_memLp hφ 2)
    have h2 : IntegrableOn (fun x => c * φ x) (Metric.ball 0 r') volume :=
      ((test_memLp hφ 2).integrable one_le_two).const_mul c
    have h3 : IntegrableOn (fun x => q x * (Iφ * ψ0 x)) (Metric.ball 0 r') volume :=
      hqr.integrable_mul ((test_memLp hψ0_test 2).const_mul Iφ)
    have hsub1 : ∫ x in Metric.ball 0 r', (q x - c) * φ x =
        (∫ x in Metric.ball 0 r', q x * φ x) - c * Iφ := by
      simp_rw [sub_mul]
      rw [integral_sub h1 h2, integral_const_mul]
    have hsub2 : ∫ x in Metric.ball 0 r', q x * ψ x =
        (∫ x in Metric.ball 0 r', q x * φ x) - Iφ * c := by
      have : (fun x => q x * ψ x) = fun x => q x * φ x - q x * (Iφ * ψ0 x) := by
        ext x; simp [ψ]; ring
      rw [this, integral_sub h1 h3]
      congr 1
      have : (fun x => q x * (Iφ * ψ0 x)) = fun x => Iφ * (q x * ψ0 x) := by ext x; ring
      rw [this, integral_const_mul]
    linarith
  filter_upwards [hdiff_mem.coeFn_toLp, hlp0 ▸ Lp.coeFn_zero ℝ 2
    (volume.restrict (Metric.ball (0 : Eucl 5) r'))] with x h1 h2
  have : q x - c = 0 := by rw [← h1, h2]; rfl
  linarith

open Classical in
private theorem principal_eigenspace_simple :
    ∀ (ν : ℕ → ℝ) (e : ℕ → L2B),
      (∀ k, 0 < ν k) → Antitone ν → Tendsto ν atTop (nhds 0) →
      (∀ k, dirichletT (e k) = ν k • e k) → Orthonormal ℝ e →
      (∀ f : L2B, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ L2B _ f (e k) • e k)
        atTop (nhds f)) →
      ∃ x : L2B, x ≠ 0 ∧ ∀ y : L2B, dirichletT y = ν 0 • y → ∃ c : ℝ, y = c • x := by
  intro ν e hν_pos hν_anti _ he_eig he_orth he_comp
  let μ0 : ℝ := muRoot 0
  have hμ0 : 0 < μ0 := muRoot_pos 0
  have hrayleigh : ∀ a : H01Sub, μ0 ^ 2 * ‖valCLM a‖ ^ 2 ≤ ‖a‖ ^ 2 := fun a => by
    obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
    have hv := valFn_tendsto a hu ht
    refine le_of_tendsto_of_tendsto (((hv.norm.pow 2).const_mul (μ0 ^ 2))) (ht.norm.pow 2)
      (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [gradB_norm_sq, show ‖testValLp (u n) (hu n)‖ ^ 2 = ∫ x in ball5, (u n x) ^ 2 from
      l2b_norm_sq (test_memLp (hu n) 2)]
    have hgs : ∑ i : Fin 5, ‖(testGradLp (u n) (hu n)) i‖ ^ 2 =
        ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i (u n) x) ^ 2 :=
      Finset.sum_congr rfl fun i _ =>
        l2b_norm_sq (test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2)
    rw [hgs, jacobi_test (hu n)]
    have hnn : 0 ≤ ∑ i : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 *
        (partialDeriv i (fun y => if y ∈ ball5 then u n y / p0Fn y else 0) x) ^ 2 :=
      Finset.sum_nonneg fun i _ => setIntegral_nonneg ball5_meas fun _ _ => by positivity
    linarith
  have hν0_le : ν 0 ≤ (μ0 ^ 2)⁻¹ := by
    let a0 : H01Sub := resH01 (e 0)
    have hval : valCLM a0 = ν 0 • e 0 := he_eig 0
    have hna : ‖a0‖ ^ 2 = ν 0 := by
      rw [← real_inner_self_eq_norm_sq, resH01_inner, hval, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_orth.1 0, one_pow, mul_one]
    have hnv : ‖valCLM a0‖ ^ 2 = (ν 0) ^ 2 := by
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (hν_pos 0), he_orth.1 0, mul_one]
    have hr := hrayleigh a0
    rw [hna, hnv] at hr
    have hp := hν_pos 0
    have h1 : μ0 ^ 2 * ν 0 ≤ 1 := by nlinarith
    exact (le_inv_comm₀ (hν_pos 0) (sq_pos_of_pos hμ0)).mpr
      (by rw [inv_eq_one_div, le_div_iff₀ (hν_pos 0)]; exact h1)
  have hν0_ge : (μ0 ^ 2)⁻¹ ≤ ν 0 := by
    have hex_k : ∃ k, @inner ℝ L2B _ (phiLp 0) (e k) ≠ 0 := by
      by_contra hall
      have h0 : ∀ k, @inner ℝ L2B _ (phiLp 0) (e k) = 0 := fun k => by
        by_contra hk; exact hall ⟨k, hk⟩
      have ht := he_comp (phiLp 0)
      simp_rw [h0, zero_smul, Finset.sum_const_zero] at ht
      have heq : phiLp 0 = 0 := tendsto_nhds_unique ht tendsto_const_nhds
      have hn := phiLp_norm 0
      rw [heq, norm_zero] at hn; norm_num at hn
    obtain ⟨k, hk⟩ := hex_k
    have heq_ν : (μ0 ^ 2)⁻¹ = ν k := by
      by_contra hne
      have h := dirichletT_symm.orthogonalFamily_eigenspaces hne
        ⟨phiLp 0, Module.End.mem_eigenspace_iff.mpr (phiLp_eig 0)⟩
        ⟨e k, Module.End.mem_eigenspace_iff.mpr (he_eig k)⟩
      exact hk h
    rw [heq_ν]; exact hν_anti (Nat.zero_le k)
  have hν0_eq : ν 0 = (μ0 ^ 2)⁻¹ := le_antisymm hν0_le hν0_ge
  have hp0_mem : MemLp p0Fn 2 muB := (psi_mem_H01 0).1.neg
  refine ⟨hp0_mem.toLp p0Fn, ?_, fun y hy => ?_⟩
  · intro h0
    have hn : ‖hp0_mem.toLp p0Fn‖ ^ 2 = ∫ x in ball5, (psi μ0 x) ^ 2 := by
      rw [l2b_norm_sq hp0_mem]; refine setIntegral_congr_fun ball5_meas fun x _ => by simp [p0Fn,
        μ0]
    rw [h0, norm_zero, zero_pow two_ne_zero, psi_L2_sq 0] at hn
    have : 0 < c5 * μ0 ^ 4 / (2 * (1 + μ0 ^ 2)) := by have := c5_pos; positivity
    linarith
  · rw [hν0_eq] at hy
    let a : H01Sub := resH01 y
    have hva : valCLM a = (μ0 ^ 2)⁻¹ • y := hy
    have hray_eq : ‖a‖ ^ 2 = μ0 ^ 2 * ‖valCLM a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, resH01_inner, hva, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hμ0))]
      have : μ0 ^ 2 ≠ 0 := (sq_pos_of_pos hμ0).ne'
      field_simp
    obtain ⟨u, hu, ht⟩ := (mem_H01Sub_iff a.1).mp a.2
    have hv := valFn_tendsto a hu ht
    let qn : ℕ → Eucl 5 → ℝ := fun n x => if x ∈ ball5 then u n x / p0Fn x else 0
    have hrem_zero : Tendsto (fun n => ∑ i : Fin 5,
        ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2) atTop (nhds 0) := by
      have heq : ∀ n, (∑ i : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2) =
          ‖testGradLp (u n) (hu n)‖ ^ 2 - μ0 ^ 2 * ‖testValLp (u n) (hu n)‖ ^ 2 := fun n => by
        rw [gradB_norm_sq, show ‖testValLp (u n) (hu n)‖ ^ 2 = ∫ x in ball5, (u n x) ^ 2 from
          l2b_norm_sq (test_memLp (hu n) 2)]
        have hgs : ∑ i : Fin 5, ‖(testGradLp (u n) (hu n)) i‖ ^ 2 =
            ∑ i : Fin 5, ∫ x in ball5, (partialDeriv i (u n) x) ^ 2 :=
          Finset.sum_congr rfl fun i _ =>
            l2b_norm_sq (test_memLp (test_hasCompactSupport_partialDeriv i (hu n)) 2)
        rw [hgs, jacobi_test (hu n)]; ring
      simp_rw [heq]
      have hlim := (ht.norm.pow 2).sub ((hv.norm.pow 2).const_mul (μ0 ^ 2))
      have hreq : ‖a.1‖ ^ 2 - μ0 ^ 2 * ‖valFn a‖ ^ 2 = 0 := by
        change ‖a‖ ^ 2 - μ0 ^ 2 * ‖valCLM a‖ ^ 2 = 0; rw [hray_eq, sub_self]
      rwa [hreq] at hlim
    let q : Eucl 5 → ℝ := fun x => if x ∈ ball5 then (valCLM a : Eucl 5 → ℝ) x / p0Fn x else 0
    have hball_const : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)), q x = c := by
      intro r' ⟨hr'0, hr'1⟩
      let r : ℝ := (r' + 1) / 2
      have hrr : r' < r := by dsimp [r]; linarith
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hne_cb : (Metric.closedBall (0 : Eucl 5) r).Nonempty :=
        ⟨0, Metric.mem_closedBall_self (by linarith)⟩
      obtain ⟨x0, hx0, hxmin⟩ := (isCompact_closedBall (0 : Eucl 5) r).exists_isMinOn hne_cb
        p0Fn_smooth.continuous.continuousOn
      have hδ : 0 < p0Fn x0 := p0Fn_pos (Metric.closedBall_subset_ball hr1 hx0)
      have hp0_ge : ∀ x ∈ Metric.ball (0 : Eucl 5) r, p0Fn x0 ≤ p0Fn x :=
        fun x hx => hxmin (Metric.ball_subset_closedBall hx)
      have hBr_sub : Metric.ball (0 : Eucl 5) r ⊆ ball5 := Metric.ball_subset_ball hr1.le
      have hq_mem : MemLp q 2 (volume.restrict (Metric.ball 0 r)) := by
        have hva_r : MemLp (valCLM a : Eucl 5 → ℝ) 2 (volume.restrict (Metric.ball 0 r)) :=
          (Lp.memLp (valCLM a)).mono_measure (Measure.restrict_mono hBr_sub le_rfl)
        have hasm : AEStronglyMeasurable q (volume.restrict (Metric.ball 0 r)) := by
          refine (hva_r.aestronglyMeasurable.mul
            ((ContinuousOn.inv₀ p0Fn_smooth.continuous.continuousOn
              (fun x hx => (p0Fn_pos (hBr_sub hx)).ne')).aestronglyMeasurable
                measurableSet_ball)).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          simp only [q, if_pos (hBr_sub hx), div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
        refine ⟨hasm, lt_of_le_of_lt ?_ ((hva_r.const_mul (p0Fn x0)⁻¹).eLpNorm_lt_top)⟩
        refine eLpNorm_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr
          (ae_of_all _ fun x hx => ?_))
        have hpx : 0 < p0Fn x := hδ.trans_le (hp0_ge x hx)
        dsimp only [q]; rw [if_pos (hBr_sub hx), Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_mul, abs_of_pos hpx, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hp0_ge x hx)) (abs_nonneg _)
      refine zero_weak_grad_ae_const hr'0 hrr hq_mem fun i φ hφ => ?_
      have hφ_b5 : IsTestFunction ball5 φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hBr_sub⟩
      have hqn_smooth : ∀ n, ContDiff ℝ (1 : ℕ) (qn n) := fun n => by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ ball5
        · have hev : qn n =ᶠ[nhds x] fun z => u n z / p0Fn z := by
            filter_upwards [(Metric.isOpen_ball : IsOpen ball5).mem_nhds hx] with z (hz : z ∈
              ball5); dsimp only [qn]; rw [if_pos hz]
          exact ((((hu n).1.of_le (by simp)).contDiffAt).div
            ((p0Fn_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (p0Fn_pos
              hx).ne').congr_of_eventuallyEq hev
        · have hev : qn n =ᶠ[nhds x] 0 := by
            filter_upwards [(isClosed_tsupport (u n)).isOpen_compl.mem_nhds
              (fun hm => hx ((hu n).2.2 hm))] with z hz
            have huz : u n z = 0 := image_eq_zero_of_notMem_tsupport hz
            by_cases hzb : z ∈ ball5 <;> simp [qn, hzb, huz]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hibp_n : ∀ n, ∫ x in Metric.ball 0 r, qn n x * partialDeriv i φ x =
          - ∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x := fun n => by
        have h := ibp_c1_test i (hqn_smooth n) hφ_b5
        have hdφ := test_hasCompactSupport_partialDeriv i hφ
        have heq1 : ∫ x in Metric.ball 0 r, qn n x * partialDeriv i φ x =
            ∫ x in ball5, qn n x * partialDeriv i φ x := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator ball5_meas]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hxr : x ∈ Metric.ball (0 : Eucl 5) r
          · simp [hxr, hBr_sub hxr]
          · rw [indicator_of_notMem hxr]; by_cases hxb : x ∈ ball5 <;>
              simp [hxb, test_zero_of_not_mem hdφ hxr]
        have heq2 : ∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x =
            ∫ x in ball5, partialDeriv i (qn n) x * φ x := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator ball5_meas]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hxr : x ∈ Metric.ball (0 : Eucl 5) r
          · simp [hxr, hBr_sub hxr]
          · rw [indicator_of_notMem hxr]; by_cases hxb : x ∈ ball5 <;>
              simp [hxb, test_zero_of_not_mem hφ hxr]
        rw [heq1, heq2, h]
      have hlhs_t : Tendsto (fun n => ∫ x in Metric.ball 0 r, qn n x * partialDeriv i φ x)
          atTop (nhds (∫ x in Metric.ball 0 r, q x * partialDeriv i φ x)) := by
        have hdφ := test_hasCompactSupport_partialDeriv i hφ
        let w : Eucl 5 → ℝ := fun x =>
          if x ∈ Metric.ball 0 r then partialDeriv i φ x / p0Fn x else 0
        have hwm : MemLp w 2 muB := by
          let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
          obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Eucl 5) r).exists_bound_of_continuousOn
            hdφ.1.continuous.continuousOn
          have hasm : AEStronglyMeasurable w muB := by
            have heq : w = (Metric.ball 0 r).indicator (fun x => partialDeriv i φ x / p0Fn x) := by
              ext x
              by_cases hx : x ∈ Metric.ball (0 : Eucl 5) r
              · dsimp only [w]; rw [if_pos hx, indicator_of_mem hx]
              · dsimp only [w]; rw [if_neg hx, indicator_of_notMem hx]
            rw [heq]
            have hc_on : ContinuousOn (fun x => partialDeriv i φ x / p0Fn x) (Metric.ball 0 r) :=
              (test_hasCompactSupport_partialDeriv i hφ).1.continuous.continuousOn.div
                p0Fn_smooth.continuous.continuousOn (fun x hx => (p0Fn_pos (hBr_sub hx)).ne')
            exact ((aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
              (hc_on.aestronglyMeasurable measurableSet_ball)).restrict
          refine MemLp.of_bound hasm (max C 0 / p0Fn x0) (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Metric.ball 0 r
          · simp only [w, if_pos hx, Real.norm_eq_abs, abs_div,
              abs_of_pos (hδ.trans_le (hp0_ge x hx))]
            exact div_le_div₀ (le_max_right _ _)
              (le_trans (show |partialDeriv i φ x| ≤
                C by simpa [Real.norm_eq_abs] using hC x (Metric.ball_subset_closedBall hx))
                (le_max_left _ _)) hδ (hp0_ge x hx)
          · simp only [w, if_neg hx, norm_zero]; exact div_nonneg (le_max_right _ _) hδ.le
        have h1 := Filter.Tendsto.inner (𝕜 := ℝ) hv (tendsto_const_nhds (x := hwm.toLp w))
        have heq_n : ∀ n, @inner ℝ L2B _ (testValLp (u n) (hu n)) (hwm.toLp w) =
            ∫ x in Metric.ball 0 r, qn n x * partialDeriv i φ x := fun n => by
          rw [testValLp, l2b_inner (test_memLp (hu n) 2) hwm,
            ← integral_indicator ball5_meas, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hxr : x ∈ Metric.ball (0 : Eucl 5) r
          · have hxb : x ∈ ball5 := hBr_sub hxr
            rw [indicator_of_mem hxb, indicator_of_mem hxr]
            dsimp only [w, qn]; rw [if_pos hxr, if_pos hxb]; ring
          · rw [indicator_of_notMem hxr]
            by_cases hxb : x ∈ ball5
            · rw [indicator_of_mem hxb]; dsimp only [w]; rw [if_neg hxr, mul_zero]
            · rw [indicator_of_notMem hxb]
        have heq_lim : @inner ℝ L2B _ (valCLM a) (hwm.toLp w) =
            ∫ x in Metric.ball 0 r, q x * partialDeriv i φ x := by
          rw [L2.inner_def]
          have hc : ∫ x, inner ℝ ((valCLM a : Eucl 5 → ℝ) x) ((hwm.toLp w : Eucl 5 → ℝ) x) ∂muB =
              ∫ x in ball5, (Metric.ball 0 r).indicator (fun z => q z * partialDeriv i φ z) x := by
            refine integral_congr_ae ?_
            filter_upwards [hwm.coeFn_toLp, ae_restrict_mem ball5_meas] with x hwx hxb
            change ((hwm.toLp w : Eucl 5 → ℝ) x) * ((valCLM a : Eucl 5 → ℝ) x) = _
            rw [hwx]
            by_cases hxr : x ∈ Metric.ball (0 : Eucl 5) r
            · rw [indicator_of_mem hxr]; dsimp only [w, q]; rw [if_pos hxr, if_pos hxb]; ring
            · rw [indicator_of_notMem hxr]; dsimp only [w]; rw [if_neg hxr, zero_mul]
          rw [hc, integral_indicator measurableSet_ball,
            Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left hBr_sub]
        change Tendsto _ atTop (nhds (@inner ℝ L2B _ (valCLM a) (hwm.toLp w))) at h1
        rw [heq_lim] at h1
        exact h1.congr heq_n
      have hrhs_t : Tendsto (fun n => - ∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x)
          atTop (nhds 0) := by
        suffices habs : Tendsto (fun n => |∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x|)
            atTop (nhds 0) by
          have : Tendsto (fun n => ∫ x in Metric.ball 0 r, partialDeriv i (qn n) x *
            φ x) atTop (nhds 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
          simpa using this.neg
        let φm : MemLp φ 2 (volume.restrict (Metric.ball 0 r)) := test_memLp hφ 2
        let Cφ : ℝ := ‖φm.toLp φ‖ / p0Fn x0
        refine squeeze_zero (fun _ => abs_nonneg _) (fun n =>
          show |∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x| ≤
            Cφ * Real.sqrt (∑ l : Fin 5,
              ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2) from ?_) ?_
        · have hdqn_c : Continuous (partialDeriv i (qn n)) :=
            contDiff_partialDeriv i (k := (0 : ℕ∞)) (hqn_smooth n) |>.continuous
          have hdqn_m : MemLp (partialDeriv i (qn n)) 2 (volume.restrict (Metric.ball 0 r)) := by
            let _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Eucl 5) r)) :=
              ⟨by simpa using (measure_ball_lt_top (x := (0 : Eucl 5)) (r := r))⟩
            obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Eucl 5) r).exists_bound_of_continuousOn
              hdqn_c.continuousOn
            exact MemLp.of_bound hdqn_c.aestronglyMeasurable C
              ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx =>
                hC x (Metric.ball_subset_closedBall hx)))
          have hcs : |∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x| ≤
              ‖hdqn_m.toLp _‖ * ‖φm.toLp φ‖ := by
            have hinn : @inner ℝ (Lp ℝ 2 (volume.restrict (Metric.ball 0 r))) _
                (hdqn_m.toLp _) (φm.toLp φ) =
                ∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x := by
              rw [L2.inner_def]; refine integral_congr_ae ?_
              filter_upwards [hdqn_m.coeFn_toLp, φm.coeFn_toLp] with x h1 h2
              simp [h1, h2, mul_comm]
            rw [← hinn]; exact abs_real_inner_le_norm _ _
          have hnorm_le : ‖hdqn_m.toLp _‖ ≤
              (p0Fn x0)⁻¹ * Real.sqrt (∑ l : Fin 5,
                ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2) := by
            have hsq : (p0Fn x0) ^ 2 * ‖hdqn_m.toLp _‖ ^ 2 ≤
                ∑ l : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2 := by
              have h1 : ‖hdqn_m.toLp _‖ ^ 2 =
                  ∫ x in Metric.ball 0 r, (partialDeriv i (qn n) x) ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
                filter_upwards [hdqn_m.coeFn_toLp] with x hx; simp [hx, sq]
              rw [h1, ← integral_const_mul]
              have hhi : IntegrableOn (fun x => (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2)
                  ball5 volume := by
                have hc2 : Continuous (fun x => (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2) :=
                  (p0Fn_smooth.continuous.pow 2).mul (hdqn_c.pow 2)
                have hcs2 : HasCompactSupport (partialDeriv i (qn n)) := by
                  refine HasCompactSupport.of_support_subset_isCompact (hu n).2.1 fun x hx => ?_
                  by_contra hnu
                  have hev : qn n =ᶠ[nhds x] 0 := by
                    filter_upwards [(isClosed_tsupport (u n)).isOpen_compl.mem_nhds hnu] with z hz
                    have : u n z = 0 := image_eq_zero_of_notMem_tsupport hz
                    by_cases hzb : z ∈ ball5 <;> simp [qn, hzb, this]
                  exact hx (by simp [partialDeriv, hev.fderiv_eq])
                exact (hc2.integrable_of_hasCompactSupport
                  ((hcs2.comp_left (zero_pow two_ne_zero)).mul_left)).restrict
              have hle1 : ∫ x in Metric.ball 0 r, (p0Fn x0) ^ 2 * (partialDeriv i (qn n) x) ^ 2 ≤
                  ∫ x in Metric.ball 0 r, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2 :=
                setIntegral_mono_on (hdqn_m.integrable_sq.const_mul _)
                  (hhi.mono_set hBr_sub)
                  measurableSet_ball fun x hx =>
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hp0_ge x hx) 2)
                      (sq_nonneg _)
              have hle2 : ∫ x in Metric.ball 0 r, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2 ≤
                  ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2 :=
                setIntegral_mono_set hhi (ae_of_all _ fun _ => by positivity) hBr_sub.eventuallyLE
              have hle3 : ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv i (qn n) x) ^ 2 ≤
                  ∑ l : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2 :=
                Finset.single_le_sum
                  (f := fun l : Fin 5 => ∫ x in ball5, (p0Fn x) ^ 2 *
                    (partialDeriv l (qn n) x) ^ 2)
                  (fun _ _ => setIntegral_nonneg ball5_meas fun _ _ => by positivity)
                  (Finset.mem_univ i)
              exact (hle1.trans hle2).trans hle3
            have hdiv : ‖hdqn_m.toLp _‖ ^ 2 ≤ (p0Fn x0)⁻¹ ^ 2 *
                ∑ l : Fin 5, ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (p0Fn x0)⁻¹)
              rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul] at this
            have hrt := Real.le_sqrt_of_sq_le hdiv
            rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hδ.le)] at hrt
          calc |∫ x in Metric.ball 0 r, partialDeriv i (qn n) x * φ x|
              ≤ ((p0Fn x0)⁻¹ * Real.sqrt (∑ l : Fin 5,
                  ∫ x in ball5, (p0Fn x) ^ 2 * (partialDeriv l (qn n) x) ^ 2)) * ‖φm.toLp φ‖ :=
                hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
            _ = Cφ * Real.sqrt _ := by dsimp [Cφ]; ring
        · simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hrem_zero).const_mul Cφ
      exact tendsto_nhds_unique hlhs_t (by simpa [hibp_n] using hrhs_t)
    let rn : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
    have hrn_mem : ∀ m, rn m ∈ Ioo (0 : ℝ) 1 := fun m => by
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact ⟨by linarith, by linarith⟩
    choose cm hcm using fun m => hball_const (rn m) (hrn_mem m)
    have hcm_eq : ∀ m, cm m = cm 0 := fun m => by
      have hsub : Metric.ball (0 : Eucl 5) (rn 0) ⊆ Metric.ball 0 (rn m) :=
        Metric.ball_subset_ball (by
          dsimp [rn]
          have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((0 : ℝ) + 2) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          linarith)
      have hae1 : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 (rn 0))), q x = cm m :=
        ae_mono (Measure.restrict_mono hsub le_rfl) (hcm m)
      have hpos_m : 0 < volume (Metric.ball (0 : Eucl 5) (rn 0)) :=
        Metric.measure_ball_pos volume 0 (hrn_mem 0).1
      have hne_ae : ∃ x, q x = cm m ∧ q x = cm 0 := by
        have hae := hae1.and (hcm 0)
        by_contra hno
        have h0 : volume.restrict (Metric.ball (0 : Eucl 5) (rn 0)) univ = 0 := by
          refine measure_mono_null (fun x _ h => hno ⟨x, h⟩) (ae_iff.mp hae)
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h0
        exact hpos_m.ne' h0
      obtain ⟨_, h1, h2⟩ := hne_ae
      exact h1.symm.trans h2
    have hq_all : ∀ᵐ x ∂muB, q x = cm 0 := by
      have hunion : (⋃ m, Metric.ball (0 : Eucl 5) (rn m)) = ball5 := by
        ext x
        simp only [rn, ball5, mem_iUnion, Metric.mem_ball, dist_zero_right]
        refine ⟨fun ⟨m, hm⟩ => hm.trans (hrn_mem m).2, fun hx => ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - ‖x‖))
        refine ⟨m, ?_⟩
        have h1 : 0 < 1 - ‖x‖ := sub_pos.mpr hx
        have h2 : (1 : ℝ) / ((m : ℝ) + 2) < 1 - ‖x‖ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ h1).mp hm; nlinarith
        linarith
      rw [ae_iff, muB, Measure.restrict_apply' ball5_meas]
      have hsub : {x | ¬q x = cm 0} ∩ ball5 ⊆
          ⋃ m, {x | ¬q x = cm 0} ∩ Metric.ball 0 (rn m) := fun x ⟨h1, h2⟩ => by
        rw [← hunion, mem_iUnion] at h2; obtain ⟨m, hm⟩ := h2
        exact mem_iUnion.mpr ⟨m, h1, hm⟩
      refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
      have hm := hcm m; rw [hcm_eq m] at hm
      simpa [ae_iff, Measure.restrict_apply' measurableSet_ball] using hm
    have hva_eq : valCLM a = cm 0 • hp0_mem.toLp p0Fn := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hq_all, ae_restrict_mem ball5_meas,
        Lp.coeFn_smul (cm 0) (hp0_mem.toLp p0Fn), hp0_mem.coeFn_toLp] with x hqx hxb hsm hp0x
      rw [hsm, Pi.smul_apply, hp0x, smul_eq_mul]
      simp only [q, if_pos hxb] at hqx
      exact (div_eq_iff (p0Fn_pos hxb).ne').mp hqx
    refine ⟨μ0 ^ 2 * cm 0, ?_⟩
    have hy_eq : y = μ0 ^ 2 • valCLM a := by
      rw [hva, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hμ0).ne', one_smul]
    rw [hy_eq, hva_eq, smul_smul]

private def I01 : Set ℝ := Ioo 0 1

private noncomputable def muI : Measure ℝ := volume.restrict I01

private abbrev L2I : Type := Lp ℝ 2 muI

private theorem isFiniteMeasure_muI : IsFiniteMeasure muI :=
  ⟨by simp [muI, I01]⟩

private theorem orthog_zero_I01 (f : L2I)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ I01 →
      ∫ r in I01, (f : ℝ → ℝ) r * φ r = 0) : f = 0 := by
  let K : ℕ → Set ℝ := fun n => Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))
  have hKc : ∀ n, IsCompact (K n) := fun _ => isCompact_Icc
  have hKs : ∀ n, K n ⊆ I01 := fun n r hr => by
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    exact ⟨lt_of_lt_of_le hp hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩
  have hKu : (⋃ n, K n) = I01 := by
    ext r
    simp only [K, I01, mem_iUnion, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨n, h⟩ => hKs n h, fun ⟨hr0, hr1⟩ => ?_⟩
    let d : ℝ := min r (1 - r)
    have hd : 0 < d := lt_min hr0 (sub_pos.mpr hr1)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    have hlt : 1 / ((n : ℝ) + 3) < d := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hd).mp hn; nlinarith
    exact ⟨n, (hlt.trans_le (min_le_left _ _)).le,
      by linarith [hlt.trans_le (min_le_right r (1 - r))]⟩
  exact orthog_zero_of_dense_test isOpen_Ioo (by simp) K hKc hKs hKu f horth

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private noncomputable def greenK (r s : ℝ) : ℝ :=
  let a : ℝ := min (clamp01 r) (clamp01 s)
  let b : ℝ := max (clamp01 r) (clamp01 s)
  if b = 0 then 0 else (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2)

private theorem greenK_symm (r s : ℝ) : greenK r s = greenK s r := by
  simp only [greenK, min_comm (clamp01 r) (clamp01 s), max_comm (clamp01 r) (clamp01 s)]

private theorem greenK_bounds (r s : ℝ) :
    0 ≤ greenK r s ∧ greenK r s ≤ (1 / 3) * max (clamp01 r) (clamp01 s) ∧
      greenK r s ≤ 1 / 3 := by
  let a : ℝ := min (clamp01 r) (clamp01 s)
  let b : ℝ := max (clamp01 r) (clamp01 s)
  have ha0 : 0 ≤ a := le_min (clamp01_mem r).1 (clamp01_mem s).1
  have hab : a ≤ b := min_le_max
  have hb1 : b ≤ 1 := max_le (clamp01_mem r).2 (clamp01_mem s).2
  have hb0 : 0 ≤ b := ha0.trans hab
  change 0 ≤ (if b = 0 then 0 else (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2)) ∧
    (if b = 0 then 0 else (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2)) ≤ (1 / 3) * b ∧
    (if b = 0 then 0 else (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2)) ≤ 1 / 3
  by_cases h0 : b = 0
  · simp [h0]
  · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm h0)
    rw [if_neg h0]
    have hge1 : 1 ≤ b⁻¹ := one_le_inv₀ hbp |>.mpr hb1
    have hle1 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
    have hnn : 0 ≤ (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have hub : (1 / 3) * a ^ 2 * (b⁻¹ - b ^ 2) ≤ (1 / 3) * b := by
      have h1 : a ^ 2 * (b⁻¹ - b ^ 2) ≤ a ^ 2 * b⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b]) (sq_nonneg a)
      have h2 : a ^ 2 * b⁻¹ ≤ b ^ 2 * b⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 hab 2) (inv_nonneg.mpr hb0)
      have h3 : b ^ 2 * b⁻¹ = b := by rw [sq, mul_assoc, mul_inv_cancel₀ h0, mul_one]
      linarith
    exact ⟨hnn, hub, hub.trans (by linarith)⟩

private theorem greenK_continuous : Continuous (Function.uncurry greenK) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r0, s0⟩
  have hcl_c : Continuous clamp01 :=
    continuous_const.max (continuous_const.min continuous_id)
  have ha_c : Continuous (fun p : ℝ × ℝ => min (clamp01 p.1) (clamp01 p.2)) :=
    (hcl_c.comp continuous_fst).min (hcl_c.comp continuous_snd)
  have hb_c : Continuous (fun p : ℝ × ℝ => max (clamp01 p.1) (clamp01 p.2)) :=
    (hcl_c.comp continuous_fst).max (hcl_c.comp continuous_snd)
  let b0 : ℝ := max (clamp01 r0) (clamp01 s0)
  by_cases hb0 : b0 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp (hb_c.continuousAt (x := (r0, s0))) ε hε
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have h0val : Function.uncurry greenK (r0, s0) = 0 := by
      simp [Function.uncurry, greenK, b0, hb0]
    rw [h0val, Real.dist_eq, sub_zero]; change |greenK p.1 p.2| < ε
    rw [abs_of_nonneg (greenK_bounds p.1 p.2).1]
    have hbp : max (clamp01 p.1) (clamp01 p.2) < ε := by
      have := hbd hp
      simp only [b0, hb0, Real.dist_eq, sub_zero,
        abs_of_nonneg (le_max_of_le_left (clamp01_mem p.1).1)] at this
      exact this
    linarith [(greenK_bounds p.1 p.2).2.1]
  · have hopen : IsOpen {p : ℝ × ℝ | max (clamp01 p.1) (clamp01 p.2) ≠ 0} :=
      isOpen_ne.preimage hb_c
    have hev : Function.uncurry greenK =ᶠ[nhds (r0, s0)] fun p : ℝ × ℝ =>
        (1 / 3) * (min (clamp01 p.1) (clamp01 p.2)) ^ 2 *
          ((max (clamp01 p.1) (clamp01 p.2))⁻¹ - (max (clamp01 p.1) (clamp01 p.2)) ^ 2) := by
      filter_upwards [hopen.mem_nhds hb0] with ⟨r, s⟩ hne
      simp [Function.uncurry, greenK, show max (clamp01 r) (clamp01 s) ≠ 0 from hne]
    refine ContinuousAt.congr ?_ hev.symm
    exact (((continuousAt_const.mul (ha_c.continuousAt.pow 2)).mul
      ((hb_c.continuousAt.inv₀ hb0).sub (hb_c.continuousAt.pow 2))))

private theorem greenOp_raw_memLp (f : L2I) :
    MemLp (fun r => ∫ s in I01, greenK r s * (f : ℝ → ℝ) s) 2 muI := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  have hf_int : Integrable (f : ℝ → ℝ) muI := (Lp.memLp f).integrable one_le_two
  have hc : Continuous (fun r => ∫ s in I01, greenK r s * (f : ℝ → ℝ) s) :=
    continuous_of_dominated
      (fun r => ((greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable))
      (fun r => ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds r s).1]
        exact mul_le_mul_of_nonneg_right (greenK_bounds r s).2.2 (abs_nonneg _))
      (hf_int.norm.const_mul (1 / 3))
      (ae_of_all _ fun s =>
        (greenK_continuous.comp (Continuous.prodMk_left s)).mul continuous_const)
  refine MemLp.of_bound hc.aestronglyMeasurable ((1 / 3) * ‖f‖) (ae_of_all _ fun r => ?_)
  have hkm : MemLp (fun s => greenK r s) 2 muI :=
    MemLp.of_bound (greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable
      (1 / 3) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (greenK_bounds r s).1]
        exact (greenK_bounds r s).2.2)
  have hkn : ‖hkm.toLp _‖ ≤ 1 / 3 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hkm.coeFn_toLp]
    have hbd := eLpNorm_le_of_ae_bound (μ := muI) (p := 2) (f := fun s => greenK r s)
      (C := 1 / 3) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (greenK_bounds r s).1]
        exact (greenK_bounds r s).2.2)
    have hmu : muI univ = 1 := by simp [muI, I01]
    rw [hmu, ENNReal.one_rpow, one_mul] at hbd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans
      (by rw [ENNReal.toReal_ofReal (by norm_num)])
  have hinn : @inner ℝ L2I _ (hkm.toLp _) f = ∫ s in I01, greenK r s * (f : ℝ → ℝ) s := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hkm.coeFn_toLp] with s hs; simp [hs, mul_comm]
  rw [Real.norm_eq_abs, ← hinn]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hkn (norm_nonneg f))

private theorem greenOp_raw_add (f g : L2I) :
    (greenOp_raw_memLp (f + g)).toLp _ =
      (greenOp_raw_memLp f).toLp _ + (greenOp_raw_memLp g).toLp _ := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun r => ?_)
  have hk : ∀ h : L2I, Integrable (fun s => greenK r s * (h : ℝ → ℝ) s) muI := fun h =>
    (((Lp.memLp h).integrable one_le_two).norm.const_mul (1 / 3)).mono'
      ((greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable h))
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds r s).1]
        exact mul_le_mul_of_nonneg_right (greenK_bounds r s).2.2 (abs_nonneg _))
  change (∫ s, greenK r s * ((f + g : L2I) : ℝ → ℝ) s ∂muI) =
    (∫ s, greenK r s * (f : ℝ → ℝ) s ∂muI) + ∫ s, greenK r s * (g : ℝ → ℝ) s ∂muI
  rw [← integral_add (hk f) (hk g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with s hs
  rw [hs, Pi.add_apply, mul_add]

private theorem greenOp_raw_smul (c : ℝ) (f : L2I) :
    (greenOp_raw_memLp (c • f)).toLp _ = c • (greenOp_raw_memLp f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun r => ?_)
  change (∫ s in I01, greenK r s * ((c • f : L2I) : ℝ → ℝ) s) =
    c * ∫ s in I01, greenK r s * (f : ℝ → ℝ) s
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with s hs
  rw [hs, Pi.smul_apply, smul_eq_mul]; ring

private theorem greenOp_raw_bound (f : L2I) :
    ‖(greenOp_raw_memLp f).toLp _‖ ≤ (1 / 3) * ‖f‖ := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  have hsq : ‖(greenOp_raw_memLp f).toLp _‖ ^ 2 ≤ ((1 / 3) * ‖f‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hpt : ∀ r : ℝ, |∫ s in I01, greenK r s * (f : ℝ → ℝ) s| ≤ (1 / 3) * ‖f‖ := fun r => by
      have hkm : MemLp (fun s => greenK r s) 2 muI :=
        MemLp.of_bound (greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable
          (1 / 3) (ae_of_all _ fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (greenK_bounds r s).1]
            exact (greenK_bounds r s).2.2)
      have hkn : ‖hkm.toLp _‖ ≤ 1 / 3 := by
        rw [Lp.norm_def, eLpNorm_congr_ae hkm.coeFn_toLp]
        have hbd := eLpNorm_le_of_ae_bound (μ := muI) (p := 2) (f := fun s => greenK r s)
          (C := 1 / 3) (ae_of_all _ fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (greenK_bounds r s).1]
            exact (greenK_bounds r s).2.2)
        rw [show muI univ = 1 by simp [muI, I01], ENNReal.one_rpow, one_mul] at hbd
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans
          (by rw [ENNReal.toReal_ofReal (by norm_num)])
      have hinn : @inner ℝ L2I _ (hkm.toLp _) f =
          ∫ s in I01, greenK r s * (f : ℝ → ℝ) s := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hkm.coeFn_toLp] with s hs; simp [hs, mul_comm]
      rw [← hinn]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hkn (norm_nonneg f))
    calc ∫ r, inner ℝ ((((greenOp_raw_memLp f).toLp _) : ℝ → ℝ) r)
          ((((greenOp_raw_memLp f).toLp _) : ℝ → ℝ) r) ∂muI
        = ∫ r in I01, (∫ s in I01, greenK r s * (f : ℝ → ℝ) s) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(greenOp_raw_memLp f).coeFn_toLp] with r hr
          simp [hr, sq]
      _ ≤ ∫ _ in I01, ((1 / 3) * ‖f‖) ^ 2 :=
          setIntegral_mono_on (greenOp_raw_memLp f).integrable_sq
            (integrableOn_const (hs := by simp [I01])) measurableSet_Ioo fun r _ => by
              rw [← sq_abs]
              exact sq_le_sq'
                (by linarith [abs_nonneg (∫ s in I01, greenK r s * (f : ℝ → ℝ) s), norm_nonneg f])
                (hpt r)
      _ = ((1 / 3) * ‖f‖) ^ 2 := by
          rw [setIntegral_const, show volume.real I01 = 1 by simp [I01, measureReal_def],
            one_smul]
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def greenOp : L2I →L[ℝ] L2I :=
  LinearMap.mkContinuous
    { toFun := fun f => (greenOp_raw_memLp f).toLp _
      map_add' := greenOp_raw_add
      map_smul' := greenOp_raw_smul }
    (1 / 3) greenOp_raw_bound

private theorem greenOp_symm : greenOp.toLinearMap.IsSymmetric := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  intro f g
  have hfi : Integrable (f : ℝ → ℝ) muI := (Lp.memLp f).integrable one_le_two
  have hgi : Integrable (g : ℝ → ℝ) muI := (Lp.memLp g).integrable one_le_two
  have hprod : Integrable (fun p : ℝ × ℝ => greenK p.1 p.2 * (f : ℝ → ℝ) p.2 * (g : ℝ → ℝ) p.1)
      (muI.prod muI) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ((1 / 3) * |(g : ℝ → ℝ) p.1|) * |(f : ℝ → ℝ) p.2|)
        (muI.prod muI) := (hgi.norm.const_mul (1 / 3)).mul_prod hfi.norm
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => greenK p.1 p.2 * (f : ℝ → ℝ) p.2 * (g : ℝ → ℝ) p.1) (muI.prod muI) :=
      (greenK_continuous.aestronglyMeasurable.mul (hfi.aestronglyMeasurable.comp_snd)).mul
        (hgi.aestronglyMeasurable.comp_fst)
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (greenK_bounds p.1 p.2).1]
    calc greenK p.1 p.2 * |(f : ℝ → ℝ) p.2| * |(g : ℝ → ℝ) p.1|
        = (greenK p.1 p.2 * |(g : ℝ → ℝ) p.1|) * |(f : ℝ → ℝ) p.2| := by ring
      _ ≤ ((1 / 3) * |(g : ℝ → ℝ) p.1|) * |(f : ℝ → ℝ) p.2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (greenK_bounds p.1 p.2).2.2 (abs_nonneg _))
            (abs_nonneg _)
  have hl : @inner ℝ L2I _ (greenOp f) g =
      ∫ r in I01, ∫ s in I01, greenK r s * (f : ℝ → ℝ) s * (g : ℝ → ℝ) r := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(greenOp_raw_memLp f).coeFn_toLp] with r hr
    change ((g : ℝ → ℝ) r) * ((greenOp f : ℝ → ℝ) r) = _
    rw [show (greenOp f : ℝ → ℝ) r = ∫ s in I01, greenK r s * (f : ℝ → ℝ) s from hr,
      mul_comm, integral_mul_const]
  have hr : @inner ℝ L2I _ f (greenOp g) =
      ∫ s in I01, ∫ r in I01, greenK r s * (f : ℝ → ℝ) s * (g : ℝ → ℝ) r := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(greenOp_raw_memLp g).coeFn_toLp] with s hs
    change ((greenOp g : ℝ → ℝ) s) * ((f : ℝ → ℝ) s) = _
    rw [show (greenOp g : ℝ → ℝ) s = ∫ r in I01, greenK s r * (g : ℝ → ℝ) r from hs,
      ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ => by rw [greenK_symm r s]; ring
  change @inner ℝ L2I _ (greenOp f) g = @inner ℝ L2I _ f (greenOp g)
  rw [hl, hr, integral_integral_swap hprod]

private theorem greenOp_compact : IsCompactOperator greenOp := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      greenK_continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  let subI : ∀ n : ℕ, Fin n → Set ℝ := fun n k =>
    Ioc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))
  have hkMem : ∀ (n : ℕ) (k : Fin n), MemLp (fun s => greenK ((k : ℝ) / (n : ℝ)) s) 2 muI :=
    fun n k => MemLp.of_bound (greenK_continuous.comp
      (Continuous.prodMk_right ((k : ℝ) / (n : ℝ)))).aestronglyMeasurable (1 / 3)
      (ae_of_all _ fun s => by
        change ‖greenK ((k : ℝ) / (n : ℝ)) s‖ ≤ 1 / 3
        rw [Real.norm_eq_abs, abs_of_nonneg (greenK_bounds _ s).1]
        exact (greenK_bounds _ s).2.2)
  let kLp : ∀ (n : ℕ) (k : Fin n), L2I := fun n k =>
    (hkMem n k).toLp (fun s => greenK ((k : ℝ) / (n : ℝ)) s)
  let iLp : ∀ (n : ℕ) (k : Fin n), L2I := fun n k =>
    ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc).toLp ((subI n k).indicator 1)
  let Q : ℕ → L2I →L[ℝ] L2I := fun n =>
    ∑ k : Fin (n + 1), (innerSL ℝ (kLp (n + 1) k)).smulRight (iLp (n + 1) k)
  have hQc : ∀ n, IsCompactOperator (Q n) := fun n =>
    finite_rank_isCompact Finset.univ (fun k => innerSL ℝ (kLp (n + 1) k)) (fun k => iLp (n + 1) k)
  refine isCompactOperator_of_tendsto (l := atTop) ?_ (Eventually.of_forall hQc)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hstep : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).mp hN
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [Nat.cast_succ]; nlinarith
  have hop : ‖Q n - greenOp‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun f => ?_
    have hpt : ∀ r ∈ I01,
        |(∑ k : Fin (n + 1), (@inner ℝ L2I _ (kLp (n + 1) k) f) *
          (subI (n + 1) k).indicator 1 r) -
          ∫ s in I01, greenK r s * (f : ℝ → ℝ) s| ≤ (ε / 2) * ‖f‖ := by
      intro r ⟨hr0, hr1⟩
      let M : ℕ := n + 1
      have hMp : (0 : ℝ) < M := by positivity
      let m0 : ℕ := if (M : ℝ) * r = (Nat.floor ((M : ℝ) * r) : ℝ)
        then Nat.floor ((M : ℝ) * r) - 1 else Nat.floor ((M : ℝ) * r)
      have hex_k : ∃ k0 : Fin M, r ∈ subI M k0 := by
        let fl : ℕ := Nat.floor ((M : ℝ) * r)
        by_cases heq : (M : ℝ) * r = (fl : ℝ)
        · have hfl_pos : 0 < fl := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0
            rw [h0, Nat.cast_zero] at heq; nlinarith
          have hfl_le : fl ≤ M := by
            have : (fl : ℝ) < M := by rw [← heq]; nlinarith
            exact_mod_cast this.le
          refine ⟨⟨fl - 1, by omega⟩, ?_⟩
          have hcast : ((fl - 1 : ℕ) : ℝ) = (fl : ℝ) - 1 := Nat.cast_pred hfl_pos
          simp only [subI, mem_Ioc, hcast, sub_add_cancel]
          exact ⟨by rw [div_lt_iff₀ hMp, mul_comm r, heq]; linarith,
            by rw [le_div_iff₀ hMp, mul_comm, heq]⟩
        · have hfl_lt : fl < M := by
            rw [Nat.floor_lt (by positivity)]; nlinarith
          refine ⟨⟨fl, hfl_lt⟩, ?_⟩
          simp only [subI, mem_Ioc]
          have hlo : (fl : ℝ) < (M : ℝ) * r :=
            lt_of_le_of_ne (Nat.floor_le (by positivity)) (Ne.symm heq)
          have hhi : (M : ℝ) * r < (fl : ℝ) + 1 := Nat.lt_floor_add_one _
          exact ⟨by rw [div_lt_iff₀ hMp]; linarith, by rw [le_div_iff₀ hMp]; linarith⟩
      obtain ⟨k0, hk0⟩ := hex_k
      have hdisj : ∀ k : Fin M, k ≠ k0 → r ∉ subI M k := fun k hne hmk => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (k : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have : ((k : ℝ) + 1) / M ≤ (k0 : ℝ) / M := div_le_div_of_nonneg_right hle hMp.le
          linarith [hmk.2, hk0.1]
        · have hle : (k0 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have : ((k0 : ℝ) + 1) / M ≤ (k : ℝ) / M := div_le_div_of_nonneg_right hle hMp.le
          linarith [hk0.2, hmk.1]
      have hsum : ∑ k : Fin M, (@inner ℝ L2I _ (kLp M k) f) * (subI M k).indicator 1 r =
          ∫ s in I01, greenK ((k0 : ℝ) / M) s * (f : ℝ → ℝ) s := by
        rw [Finset.sum_eq_single k0 (fun k _ hne => by simp [indicator_of_notMem (hdisj k hne)])
          (by simp)]
        simp only [indicator_of_mem hk0, Pi.one_apply, mul_one]
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hkMem M k0).coeFn_toLp] with s hs
        change ((f : ℝ → ℝ) s) * ((kLp M k0 : ℝ → ℝ) s) = _
        rw [show (kLp M k0 : ℝ → ℝ) s = greenK ((k0 : ℝ) / M) s from hs, mul_comm]
      rw [hsum]
      have hdk : ∀ s ∈ I01, |greenK ((k0 : ℝ) / M) s - greenK r s| ≤ ε / 2 := fun s hs => by
        have hk0_mem : ((k0 : ℝ) / M) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast k0.2.le) hMp.le⟩
        have hdist : dist ((k0 : ℝ) / M, s) (r, s) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm,
            abs_of_pos (sub_pos.mpr hk0.1)]
          have : r - (k0 : ℝ) / M ≤ 1 / (M : ℝ) := by
            have := hk0.2
            have hd : ((k0 : ℝ) + 1) / M - (k0 : ℝ) / M = 1 / (M : ℝ) := by field_simp; ring
            linarith
          exact this.trans_lt hstep
        have hlt := hδu ((k0 : ℝ) / M, s) ⟨hk0_mem, Ioo_subset_Icc_self hs⟩
          (r, s) ⟨⟨hr0.le, hr1.le⟩, Ioo_subset_Icc_self hs⟩ hdist
        simp only [Real.dist_eq, Function.uncurry] at hlt
        exact hlt.le
      have hfi : Integrable (f : ℝ → ℝ) muI := (Lp.memLp f).integrable one_le_two
      have hgi : ∀ t : ℝ, Integrable (fun s => greenK t s * (f : ℝ → ℝ) s) muI := fun t =>
        (hfi.norm.const_mul (1 / 3)).mono'
          ((greenK_continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable.mul
            hfi.aestronglyMeasurable)
          (ae_of_all _ fun s => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds t s).1]
            exact mul_le_mul_of_nonneg_right (greenK_bounds t s).2.2 (abs_nonneg _))
      change |(∫ s, greenK ((k0 : ℝ) / M) s * (f : ℝ → ℝ) s ∂muI) - ∫ s, greenK r s * (f : ℝ →
        ℝ) s ∂muI| ≤ _; rw [← integral_sub (hgi _) (hgi r)]
      have hfn1 : ∫ s in I01, |(f : ℝ → ℝ) s| ≤ ‖f‖ := by
        have h1m : MemLp (fun _ : ℝ => (1 : ℝ)) 2 muI := memLp_const 1
        have h1n : ‖h1m.toLp _‖ = 1 := by
          have hsq : ‖h1m.toLp _‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hc : ∫ s, inner ℝ (((h1m.toLp _) : ℝ → ℝ) s) (((h1m.toLp _) : ℝ → ℝ) s) ∂muI =
                ∫ _ in I01, (1 : ℝ) := by
              refine integral_congr_ae ?_
              filter_upwards [h1m.coeFn_toLp] with s hs
              rw [RCLike.inner_apply, conj_trivial, hs, mul_one]
            rw [hc, setIntegral_const, show volume.real I01 = 1 by simp [I01, measureReal_def],
              smul_eq_mul, mul_one]
          nlinarith [norm_nonneg (h1m.toLp _)]
        have hinn : @inner ℝ L2I _ (Lp.memLp f).abs.toLp (h1m.toLp _) =
            ∫ s in I01, |(f : ℝ → ℝ) s| := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp f).abs.coeFn_toLp, h1m.coeFn_toLp] with s h1 h2
          rw [RCLike.inner_apply, conj_trivial, h1, h2, one_mul]; rfl
        have han : ‖(Lp.memLp f).abs.toLp‖ = ‖f‖ := by
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).abs.coeFn_toLp]
          congr 1; exact eLpNorm_congr_norm_ae (ae_of_all _ fun s => by
            simp only [Pi.abs_apply, Real.norm_eq_abs, abs_abs])
        calc ∫ s in I01, |(f : ℝ → ℝ) s| = @inner ℝ L2I _ (Lp.memLp f).abs.toLp (h1m.toLp _) :=
              hinn.symm
          _ ≤ ‖(Lp.memLp f).abs.toLp‖ * ‖h1m.toLp _‖ := real_inner_le_norm _ _
          _ = ‖f‖ := by rw [han, h1n, mul_one]
      calc |∫ s in I01, (greenK ((k0 : ℝ) / M) s * (f : ℝ → ℝ) s -
              greenK r s * (f : ℝ → ℝ) s)|
          ≤ ∫ s in I01, ‖greenK ((k0 : ℝ) / M) s * (f : ℝ → ℝ) s -
              greenK r s * (f : ℝ → ℝ) s‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ s in I01, (ε / 2) * |(f : ℝ → ℝ) s| :=
            setIntegral_mono_on ((hgi _).sub (hgi r)).norm (hfi.norm.const_mul (ε / 2))
              measurableSet_Ioo fun s hs => by
                rw [← sub_mul, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hdk s hs) (abs_nonneg _)
        _ = (ε / 2) * ∫ s in I01, |(f : ℝ → ℝ) s| := integral_const_mul _ _
        _ ≤ (ε / 2) * ‖f‖ := mul_le_mul_of_nonneg_left hfn1 (half_pos hε).le
    have hcoe : (((Q n - greenOp) f : L2I) : ℝ → ℝ) =ᵐ[muI] fun r =>
        (∑ k : Fin (n + 1), (@inner ℝ L2I _ (kLp (n + 1) k) f) *
          (subI (n + 1) k).indicator 1 r) -
          ∫ s in I01, greenK r s * (f : ℝ → ℝ) s := by
      have hqf : Q n f = ∑ k : Fin (n + 1),
          (@inner ℝ L2I _ (kLp (n + 1) k) f) • iLp (n + 1) k := by simp [Q]
      have hsum := Lp.coeFn_finsetSum Finset.univ
        (fun k : Fin (n + 1) => (@inner ℝ L2I _ (kLp (n + 1) k) f) • iLp (n + 1) k)
      have hsm : ∀ k : Fin (n + 1),
          (((@inner ℝ L2I _ (kLp (n + 1) k) f) • iLp (n + 1) k : L2I) : ℝ → ℝ) =ᵐ[muI]
            fun r => (@inner ℝ L2I _ (kLp (n + 1) k) f) * (subI (n + 1) k).indicator 1 r :=
        fun k => by
          filter_upwards [Lp.coeFn_smul (@inner ℝ L2I _ (kLp (n + 1) k) f) (iLp (n + 1) k),
            ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc).coeFn_toLp] with r h1 h2
          rw [h1, Pi.smul_apply, show (iLp (n + 1) k : ℝ → ℝ) r =
            (subI (n + 1) k).indicator 1 r from h2, smul_eq_mul]
      filter_upwards [Lp.coeFn_sub (Q n f) (greenOp f), hqf ▸ hsum,
        eventually_all.mpr hsm, (greenOp_raw_memLp f).coeFn_toLp] with r h1 h2 h3 h4
      rw [sub_apply, h1, Pi.sub_apply, h2, Finset.sum_apply,
        show (greenOp f : ℝ → ℝ) r = _ from h4]
      congr 1; exact Finset.sum_congr rfl fun k _ => h3 k
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    have hbd := eLpNorm_le_of_ae_bound (μ := muI) (p := 2) (C := (ε / 2) * ‖f‖)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
        rw [Real.norm_eq_abs]; exact hpt r hr))
    rw [show muI univ = 1 by simp [muI, I01], ENNReal.one_rpow, one_mul] at hbd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  linarith

private noncomputable def greenFn (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / 3) * r ^ 2 * (∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * f s) +
    (1 / 3) * (r⁻¹ - r ^ 2) * (∫ s in Ioo 0 r, s ^ 2 * f s)

private noncomputable def greenDeriv (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 / 3) * r * (∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * f s) -
    (1 / 3) * ((r⁻¹) ^ 2 + 2 * r) * (∫ s in Ioo 0 r, s ^ 2 * f s)

private theorem greenFn_eq_integral {f : ℝ → ℝ} (hf : Integrable f muI) {r : ℝ} (hr : r ∈ I01) :
    ∫ s in I01, greenK r s * f s = greenFn f r := by
  have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
  have hki : Integrable (fun s => greenK r s * f s) muI :=
    (hf.norm.const_mul (1 / 3)).mono'
      ((greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
      (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds r s).1]
        exact mul_le_mul_of_nonneg_right (greenK_bounds r s).2.2 (abs_nonneg _))
  have hsplit := (integral_add_compl (s := Iic r) measurableSet_Iic hki).symm
  have h1 : muI.restrict (Iic r) = volume.restrict (Ioo 0 r) := by
    rw [muI, Measure.restrict_restrict measurableSet_Iic]
    have hset : (Iic r ∩ I01 : Set ℝ) =ᵐ[volume] Ioo 0 r := by
      have hrn : ∀ᵐ s : ℝ ∂volume, s ≠ r := by simp [ae_iff]
      filter_upwards [hrn] with s hsr
      change (s ∈ Iic r ∩ I01) = (s ∈ Ioo 0 r)
      refine propext ⟨fun ⟨h1, h2, _⟩ => ⟨h2, lt_of_le_of_ne h1 hsr⟩,
        fun ⟨h1, h2⟩ => ⟨h2.le, h1, h2.trans hr1⟩⟩
    exact Measure.restrict_congr_set hset
  have h2 : muI.restrict (Iic r)ᶜ = volume.restrict (Ioc r 1) := by
    rw [muI, Measure.restrict_restrict measurableSet_Iic.compl, compl_Iic]
    have hset : (Ioi r ∩ I01 : Set ℝ) =ᵐ[volume] Ioc r 1 := by
      have h1n : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by simp [ae_iff]
      filter_upwards [h1n] with s hs1
      change (s ∈ Ioi r ∩ I01) = (s ∈ Ioc r 1)
      refine propext ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2.le⟩,
        fun ⟨h1, h2⟩ => ⟨h1, hr0.trans h1, lt_of_le_of_ne h2 hs1⟩⟩
    exact Measure.restrict_congr_set hset
  change (∫ s, greenK r s * f s ∂muI) = greenFn f r
  rw [hsplit, h1, h2]
  have hi_lo : ∫ s in Ioo 0 r, greenK r s * f s =
      (1 / 3) * (r⁻¹ - r ^ 2) * ∫ s in Ioo 0 r, s ^ 2 * f s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hcr : clamp01 r = r := clamp01_of_mem ⟨hr0.le, hr1.le⟩
    have hcs : clamp01 s = s := clamp01_of_mem ⟨hs.1.le, (hs.2.trans hr1).le⟩
    simp only [greenK, hcr, hcs, min_eq_right hs.2.le, max_eq_left hs.2.le, if_neg hr0.ne']
    ring
  have hi_hi : ∫ s in Ioc r 1, greenK r s * f s =
      (1 / 3) * r ^ 2 * ∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * f s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hsp : 0 < s := hr0.trans hs.1
    have hcr : clamp01 r = r := clamp01_of_mem ⟨hr0.le, hr1.le⟩
    have hcs : clamp01 s = s := clamp01_of_mem ⟨hsp.le, hs.2⟩
    simp only [greenK, hcr, hcs, min_eq_left hs.1.le, max_eq_right hs.1.le, if_neg hsp.ne']
    ring
  rw [hi_lo, hi_hi, greenFn, add_comm]

private theorem greenOp_injective {f : L2I} (hf0 : greenOp f = 0) : f = 0 := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  refine orthog_zero_I01 f fun φ hφc hφs hφsub => ?_
  obtain ⟨δ, hδ, hth⟩ := hφs.exists_thickening_subset_open isOpen_Ioo hφsub
  have hφ_zero_le : ∀ s : ℝ, s ≤ δ / 2 → φ s = 0 := fun s hs =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have : s ∈ Ioo (0 : ℝ) 1 := hth (Metric.mem_thickening_iff.mpr
        ⟨s, hm, by simp [hδ]⟩)
      have hs' : s - δ / 2 ∈ Ioo (0 : ℝ) 1 := hth (Metric.mem_thickening_iff.mpr
        ⟨s, hm, by rw [Real.dist_eq, show s - δ / 2 - s = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]; linarith⟩)
      linarith [hs'.1]
  let ψ : ℝ → ℝ := fun s => if s ≤ 0 then 0 else (2 / s ^ 2) * φ s - deriv (deriv φ) s
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := contDiff_deriv_of_top hφc
  have hφ2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) := contDiff_deriv_of_top hφ1
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s < δ / 2
    · have hev : ψ =ᶠ[nhds s] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t (ht : t < δ / 2)
        have hevφ : φ =ᶠ[nhds t] 0 := by
          filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < δ / 2)
          exact hφ_zero_le u hu.le
        have hd1 : deriv φ =ᶠ[nhds t] 0 := by
          filter_upwards [isOpen_Iio.mem_nhds ht] with u (hu : u < δ / 2)
          have h2 : φ =ᶠ[nhds u] 0 := by
            filter_upwards [isOpen_Iio.mem_nhds hu] with v (hv : v < δ / 2)
            exact hφ_zero_le v hv.le
          simp [h2.deriv_eq]
        by_cases ht0 : t ≤ 0 <;> simp [ψ, ht0, hφ_zero_le t ht.le, hd1.deriv_eq]
      exact continuousAt_const.congr hev.symm
    · have hsp : 0 < s := by linarith
      have hev : ψ =ᶠ[nhds s] fun t => (2 / t ^ 2) * φ t - deriv (deriv φ) t := by
        filter_upwards [isOpen_Ioi.mem_nhds hsp] with t (ht : 0 < t)
        simp [ψ, not_le_of_gt ht]
      exact (((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hsp.ne')).mul
        hφc.continuous.continuousAt).sub hφ2.continuous.continuousAt).congr hev.symm
  have hψ_mem : MemLp ψ 2 muI := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hψ_cont.continuousOn
    exact MemLp.of_bound hψ_cont.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs =>
        hC s (Ioo_subset_Icc_self hs)))
  have hφ_out : ∀ s : ℝ, s ∉ I01 → φ s = 0 ∧ deriv φ s = 0 := fun s hs => by
    have hns : s ∉ tsupport φ := fun hm => hs (hφsub hm)
    have hev : φ =ᶠ[nhds s] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hns] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    exact ⟨image_eq_zero_of_notMem_tsupport hns, by simp [hev.deriv_eq]⟩
  have hgreen_ψ : ∀ r ∈ I01, greenFn ψ r = φ r := fun r hr => by
    have hr0 : 0 < r := hr.1; have hr1 : r < 1 := hr.2
    let A1 : ℝ → ℝ := fun s => -(s⁻¹ - s ^ 2) * deriv φ s + (-(s⁻¹) ^ 2 - 2 * s) * φ s
    have hA1 : ∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * ψ s = -A1 r := by
      rw [← intervalIntegral.integral_of_le hr1.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A1)
        (f' := fun s => (s⁻¹ - s ^ 2) * ψ s)
        (fun s hs => by
          rw [uIcc_of_le hr1.le] at hs
          have hsp : 0 < s := lt_of_lt_of_le hr0 hs.1
          have hsne : s ≠ 0 := hsp.ne'
          have hd1a : HasDerivAt (fun t : ℝ => -(t⁻¹ - t ^ 2)) (-(-(s ^ 2)⁻¹ - 2 * s ^ 1)) s :=
            ((hasDerivAt_inv hsne).sub (hasDerivAt_pow 2 s)).neg
          have hd1b : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
            (hφ1.differentiable (by simp) s).hasDerivAt
          have hd2a : HasDerivAt (fun t : ℝ => -(t⁻¹) ^ 2 - 2 * t)
              (-(2 * s⁻¹ ^ 1 * -(s ^ 2)⁻¹) - 2 * 1) s :=
            (((hasDerivAt_inv hsne).pow 2).neg).sub ((hasDerivAt_id s).const_mul 2)
          have hd2b : HasDerivAt φ (deriv φ s) s :=
            (hφc.differentiable (by simp) s).hasDerivAt
          refine ((hd1a.mul hd1b).add (hd2a.mul hd2b)).congr_deriv ?_
          have hψs : ψ s = 2 / s ^ 2 * φ s - deriv (deriv φ) s := if_neg (not_le_of_gt hsp)
          rw [hψs]; field_simp; ring)
        ((((continuousOn_inv₀.mono fun s hs => by
          rw [uIcc_of_le hr1.le] at hs; exact (lt_of_lt_of_le hr0 hs.1).ne').sub (continuous_pow
            2).continuousOn).mul
            hψ_cont.continuousOn).intervalIntegrable)
      have hA1_1 : A1 1 = 0 := by
        obtain ⟨h1, h2⟩ := hφ_out 1 (by simp [I01]); simp [A1, h1, h2]
      rw [hftc, hA1_1, zero_sub]
    let A2 : ℝ → ℝ := fun s => -s ^ 2 * deriv φ s + 2 * s * φ s
    have hA2 : ∫ s in Ioo 0 r, s ^ 2 * ψ s = A2 r := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A2)
        (f' := fun s => s ^ 2 * ψ s)
        (fun s hs => by
          rw [uIcc_of_le hr0.le] at hs
          have hd1 := ((hasDerivAt_pow 2 s).neg).mul ((hφ1.differentiable (by simp) s).hasDerivAt)
          have hd2 := ((hasDerivAt_id s).const_mul 2).mul
            ((hφc.differentiable (by simp) s).hasDerivAt)
          refine (hd1.add hd2).congr_deriv ?_
          rcases eq_or_lt_of_le hs.1 with rfl | hsp
          · obtain ⟨h1, h2⟩ := hφ_out 0 (by simp [I01]); simp [ψ, h1, h2]
          · have hψs : ψ s = 2 / s ^ 2 * φ s - deriv (deriv φ) s := if_neg (not_le_of_gt hsp)
            rw [hψs]; simp only [id, Pi.neg_apply]
            have : s ≠ 0 := hsp.ne'
            field_simp; ring)
        (((continuous_pow 2).mul hψ_cont).intervalIntegrable 0 r)
      rw [hftc, show A2 0 = 0 by simp [A2], sub_zero]
    unfold greenFn
    rw [hA1, hA2]
    dsimp only [A1, A2]
    have : r ≠ 0 := hr0.ne'
    field_simp; ring
  have hsym := greenOp_symm f (hψ_mem.toLp ψ)
  change @inner ℝ L2I _ (greenOp f) (hψ_mem.toLp ψ) =
    @inner ℝ L2I _ f (greenOp (hψ_mem.toLp ψ)) at hsym
  rw [hf0, inner_zero_left] at hsym
  rw [L2.inner_def] at hsym
  rw [hsym]
  refine integral_congr_ae ?_
  filter_upwards [(greenOp_raw_memLp (hψ_mem.toLp ψ)).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with r hr hrm
  change (f : ℝ → ℝ) r * φ r = (((greenOp (hψ_mem.toLp ψ)) : ℝ → ℝ) r) * ((f : ℝ → ℝ) r)
  have h1 : ((greenOp (hψ_mem.toLp ψ)) : ℝ → ℝ) r =
      ∫ s in I01, greenK r s * ((hψ_mem.toLp ψ : ℝ → ℝ) s) := hr
  have h2 : ∫ s in I01, greenK r s * ((hψ_mem.toLp ψ : ℝ → ℝ) s) =
      ∫ s in I01, greenK r s * ψ s := by
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with s hs; rw [hs]
  rw [h1, h2, greenFn_eq_integral (hψ_mem.integrable one_le_two) hrm, hgreen_ψ r hrm, mul_comm]

private theorem greenFn_c2_of_quad {y : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hyc : ContinuousOn y (Ioc 0 1)) (hyb : ∀ s ∈ Ioc 0 1, |y s| ≤ C * s ^ 2) :
    (∀ r ∈ Ioo 0 1, HasDerivAt (greenFn y) (greenDeriv y r) r) ∧
    (∀ r ∈ Ioo 0 1, HasDerivAt (greenDeriv y) ((2 / r ^ 2) * greenFn y r - y r) r) ∧
    (∀ r ∈ Ioo 0 1, |greenFn y r| ≤ C * r ^ 2 ∧ |greenDeriv y r| ≤ 2 * C * r) ∧
    ContinuousOn (greenFn y) (Ioc 0 1) ∧ greenFn y 1 = 0 := by
  let g1 : ℝ → ℝ := fun s => (s⁻¹ - s ^ 2) * y s
  let g2 : ℝ → ℝ := fun s => if s ≤ 0 then 0 else s ^ 2 * y s
  have hg1_c : ContinuousOn g1 (Ioc 0 1) :=
    ((continuousOn_inv₀.mono fun s hs => hs.1.ne').sub (continuous_pow 2).continuousOn).mul hyc
  have hg1_bd : ∀ s ∈ Ioc 0 1, |g1 s| ≤ C * s := fun s hs => by
    dsimp only [g1]
    have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
      sub_nonneg.mpr ((pow_le_one₀ hs.1.le hs.2).trans (one_le_inv₀ hs.1 |>.mpr hs.2))
    rw [abs_mul, abs_of_nonneg hnn]
    calc (s⁻¹ - s ^ 2) * |y s| ≤ s⁻¹ * (C * s ^ 2) :=
          mul_le_mul (by linarith [sq_nonneg s]) (hyb s hs) (abs_nonneg _) (inv_nonneg.mpr hs.1.le)
      _ = C * s := by have := hs.1.ne'; field_simp
  have hg2_c : ContinuousOn g2 (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · refine ContinuousWithinAt.mono ?_ (subset_univ _)
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (by positivity), fun t _ ht => ?_⟩
      simp only [g2, if_pos (le_refl (0 : ℝ)), Real.dist_eq, sub_zero] at ht ⊢
      by_cases ht0 : t ≤ 0
      · simp [ht0, hε]
      · rw [if_neg ht0, abs_mul, abs_of_pos (sq_pos_of_pos (lt_of_not_ge ht0))]
        have htp : 0 < t := lt_of_not_ge ht0
        have ht1 : t < 1 := by rw [abs_of_pos htp] at ht; exact ht.trans_le (min_le_left _ _)
        have hte : t < ε / (C + 1) := by
          rw [abs_of_pos htp] at ht; exact ht.trans_le (min_le_right _ _)
        calc t ^ 2 * |y t| ≤ t ^ 2 * (C * t ^ 2) :=
              mul_le_mul_of_nonneg_left (hyb t ⟨htp, ht1.le⟩) (sq_nonneg t)
          _ = C * t ^ 4 := by ring
          _ ≤ (C + 1) * t := by
              have : t ^ 4 ≤ t := by
                calc t ^ 4 = t * t ^ 3 := by ring
                  _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ htp.le ht1.le) htp.le
                  _ = t := mul_one t
              nlinarith
          _ < ε := by
              have := (lt_div_iff₀ (show 0 < C + 1 by positivity)).mp hte
              linarith
    · have hev : g2 =ᶠ[nhdsWithin s (Icc 0 1)] fun t => t ^ 2 * y t := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsp)] with t (ht : 0 < t)
        simp [g2, not_le_of_gt ht]
      have hyw : ContinuousWithinAt y (Icc 0 1) s :=
        (hyc s ⟨hsp, hs.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Ioi 0, isOpen_Ioi, hsp, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2.2⟩⟩)
      exact (((continuous_pow 2).continuousWithinAt.mul hyw).congr_of_eventuallyEq hev
        (by simp [g2, not_le_of_gt hsp]))
  have hI1_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => ∫ s in Ioc t 1, g1 s) (-g1 r) r := fun r hr => by
    let ε : ℝ := r / 2
    have hε : 0 < ε := half_pos hr.1
    have hg1_cc : ContinuousOn g1 (Icc ε 1) :=
      hg1_c.mono fun s hs => ⟨lt_of_lt_of_le hε hs.1, hs.2⟩
    have hεr : ε < r := by dsimp [ε]; linarith [hr.1]
    have hg1_at : ContinuousAt g1 r := hg1_cc.continuousAt (Icc_mem_nhds hεr hr.2)
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hg1_cc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hεr.le)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs => hg1_cc.continuousAt (Icc_mem_nhds hs.1 hs.2)) r ⟨hεr, hr.2⟩)
      hg1_at
    have hev : (fun t => ∫ s in Ioc t 1, g1 s) =ᶠ[nhds r]
        fun t => (∫ s in ε..1, g1 s) - ∫ s in ε..t, g1 s := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨show ε < r by dsimp [ε]; linarith [hr.1], hr.2⟩]
        with t ht
      rw [← intervalIntegral.integral_of_le ht.2.le, eq_sub_iff_add_eq',
        intervalIntegral.integral_add_adjacent_intervals
          (hg1_cc.mono (fun s hs => by
            rw [uIcc_of_le ht.1.le] at hs; exact ⟨hs.1, hs.2.trans ht.2.le⟩) |>.intervalIntegrable)
          (hg1_cc.mono (fun s hs => by
            rw [uIcc_of_le ht.2.le] at hs; exact ⟨ht.1.le.trans hs.1,
              hs.2⟩) |>.intervalIntegrable)]
    exact ((h1.const_sub _).congr_of_eventuallyEq hev)
  have hI2_deriv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => ∫ s in Ioo 0 t, s ^ 2 * y s) (r ^ 2 * y r) r := fun r hr => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hg2_c.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs => hg2_c.continuousAt (Icc_mem_nhds hs.1 hs.2)) r hr)
      (hg2_c.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hev : (fun t => ∫ s in Ioo 0 t, s ^ 2 * y s) =ᶠ[nhds r]
        fun t => ∫ s in (0 : ℝ)..t, g2 s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp [g2, not_le_of_gt hs.1]
    have h2 := h1.congr_of_eventuallyEq hev
    simpa [g2, not_le_of_gt hr.1] using h2
  have hd_fn : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (greenFn y) (greenDeriv y r) r := fun r hr => by
    have hrne : r ≠ 0 := hr.1.ne'
    have ha := ((hasDerivAt_pow 2 r).const_mul (1 / 3)).mul (hI1_deriv r hr)
    have hb := (((hasDerivAt_inv hrne).sub (hasDerivAt_pow 2 r)).const_mul (1 / 3)).mul
      (hI2_deriv r hr)
    refine (ha.add hb).congr_deriv ?_
    simp only [greenDeriv, g1, Pi.sub_apply]; have := hr.1.ne'; field_simp; ring
  have hd_der : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (greenDeriv y) ((2 / r ^ 2) * greenFn y r - y r) r := fun r hr => by
    have hrne : r ≠ 0 := hr.1.ne'
    have ha1 : HasDerivAt (fun t : ℝ => (2 / 3) * t) ((2 / 3) * 1) r :=
      (hasDerivAt_id r).const_mul (2 / 3)
    have hb1 : HasDerivAt (fun t : ℝ => (1 / 3) * ((t⁻¹) ^ 2 + 2 * t))
        ((1 / 3) * (2 * r⁻¹ ^ 1 * -(r ^ 2)⁻¹ + 2 * 1)) r :=
      (((hasDerivAt_inv hrne).pow 2).add ((hasDerivAt_id r).const_mul 2)).const_mul (1 / 3)
    refine ((ha1.mul (hI1_deriv r hr)).sub (hb1.mul (hI2_deriv r hr))).congr_deriv ?_
    dsimp only [greenFn, g1]; field_simp; ring
  have hI1_bd : ∀ r ∈ Ioo (0 : ℝ) 1, |∫ s in Ioc r 1, g1 s| ≤ C := fun r hr => by
    have hgi : IntegrableOn g1 (Ioc r 1) volume :=
      ((hg1_c.mono fun s hs => ⟨lt_of_lt_of_le hr.1 hs.1, hs.2⟩).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc |∫ s in Ioc r 1, g1 s| ≤ ∫ s in Ioc r 1, ‖g1 s‖ := by
          exact abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc r 1, C := setIntegral_mono_on hgi.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs => by
            rw [Real.norm_eq_abs]
            exact (hg1_bd s ⟨hr.1.trans hs.1, hs.2⟩).trans
              (mul_le_of_le_one_right hC hs.2)
      _ = (1 - r) * C := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2.le), smul_eq_mul]
      _ ≤ C := mul_le_of_le_one_left hC (by linarith [hr.1])
  have hI2_bd : ∀ r ∈ Ioo (0 : ℝ) 1, |∫ s in Ioo 0 r, s ^ 2 * y s| ≤ C * r ^ 4 := fun r hr => by
    have heq : ∫ s in Ioo 0 r, s ^ 2 * y s = ∫ s in Ioo 0 r, g2 s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by simp [g2, not_le_of_gt hs.1]
    have hgi : IntegrableOn g2 (Ioo 0 r) volume :=
      ((hg2_c.mono fun s hs => ⟨hs.1, hs.2.trans hr.2.le⟩).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [heq]
    calc |∫ s in Ioo 0 r, g2 s| ≤ ∫ s in Ioo 0 r, ‖g2 s‖ := by
          exact abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo 0 r, C * r ^ 3 := setIntegral_mono_on hgi.norm
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs => by
            simp only [g2, if_neg (not_le_of_gt hs.1), Real.norm_eq_abs, abs_mul,
              abs_of_pos (sq_pos_of_pos hs.1)]
            calc s ^ 2 * |y s| ≤ s ^ 2 * (C * s ^ 2) :=
                  mul_le_mul_of_nonneg_left (hyb s ⟨hs.1, (hs.2.trans hr.2).le⟩) (sq_nonneg s)
              _ = C * s ^ 4 := by ring
              _ ≤ C * r ^ 3 := mul_le_mul_of_nonneg_left
                  ((pow_le_pow_of_le_one hs.1.le (hs.2.trans hr.2).le (by omega : 3 ≤ 4)).trans
                    (pow_le_pow_left₀ hs.1.le hs.2.le 3)) hC
      _ = C * r ^ 4 := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]; ring
  have hbds : ∀ r ∈ Ioo (0 : ℝ) 1,
      |greenFn y r| ≤ C * r ^ 2 ∧ |greenDeriv y r| ≤ 2 * C * r := fun r hr => by
    have hr0 := hr.1; have hr1 := hr.2
    have hnn_inv : 0 ≤ r⁻¹ - r ^ 2 :=
      sub_nonneg.mpr ((pow_le_one₀ hr0.le hr1.le).trans (one_le_inv₀ hr0 |>.mpr hr1.le))
    constructor
    · unfold greenFn
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) * r ^ 2),
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hnn_inv)]
      have h1 : (1 / 3) * r ^ 2 * |∫ s in Ioc r 1, g1 s| ≤ (1 / 3) * C * r ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hI1_bd r hr) (by positivity : (0 : ℝ) ≤ (1 / 3) * r ^ 2)
        linarith
      have h2 : (1 / 3) * (r⁻¹ - r ^ 2) * |∫ s in Ioo 0 r, s ^ 2 * y s| ≤ (1 / 3) * C * r ^ 3 := by
        calc (1 / 3) * (r⁻¹ - r ^ 2) * |∫ s in Ioo 0 r, s ^ 2 * y s|
            ≤ (1 / 3) * r⁻¹ * (C * r ^ 4) :=
              mul_le_mul (by linarith [sq_nonneg r]) (hI2_bd r hr) (abs_nonneg _) (by positivity)
          _ = (1 / 3) * C * r ^ 3 := by have := hr0.ne'; field_simp
      have h3 : r ^ 3 ≤ r ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg r) hr1.le
      nlinarith
    · unfold greenDeriv
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / 3) * r),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) * ((r⁻¹) ^ 2 + 2 * r))]
      have h1 : (2 / 3) * r * |∫ s in Ioc r 1, g1 s| ≤ (2 / 3) * C * r := by
        have := mul_le_mul_of_nonneg_left (hI1_bd r hr) (by positivity : (0 : ℝ) ≤ (2 / 3) * r)
        linarith
      have h2 : (1 / 3) * ((r⁻¹) ^ 2 + 2 * r) * |∫ s in Ioo 0 r, s ^ 2 * y s| ≤ C * r ^ 2 := by
        calc (1 / 3) * ((r⁻¹) ^ 2 + 2 * r) * |∫ s in Ioo 0 r, s ^ 2 * y s|
            ≤ (1 / 3) * (3 * (r⁻¹) ^ 2) * (C * r ^ 4) := by
              refine mul_le_mul ?_ (hI2_bd r hr) (abs_nonneg _) (by positivity)
              have : r ≤ (r⁻¹) ^ 2 :=
                hr1.le.trans (one_le_pow₀ (one_le_inv₀ hr0 |>.mpr hr1.le))
              linarith
          _ = C * r ^ 2 := by have := hr0.ne'; field_simp
      have h3 : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr0.le hr1.le
      nlinarith
  have hg1 : greenFn y 1 = 0 := by simp [greenFn]
  have hcont_1 : ContinuousWithinAt (greenFn y) (Ioc 0 1) 1 := by
    let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hyi : Integrable y muI :=
      (integrable_const C).mono' (hyc.mono Ioo_subset_Ioc_self
        |>.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
          rw [Real.norm_eq_abs]
          exact (hyb s ⟨hs.1,
            hs.2.le⟩).trans (mul_le_of_le_one_right hC (pow_le_one₀ hs.1.le hs.2.le))))
    have hgc : Continuous (fun r => ∫ s in I01, greenK r s * y s) :=
      continuous_of_dominated
        (fun r => ((greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
          hyi.aestronglyMeasurable))
        (fun r => ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds r s).1]
          exact mul_le_mul_of_nonneg_right (greenK_bounds r s).2.2 (abs_nonneg _))
        (hyi.norm.const_mul (1 / 3))
        (ae_of_all _ fun s =>
          (greenK_continuous.comp (Continuous.prodMk_left s)).mul continuous_const)
    have hval1 : ∫ s in I01, greenK 1 s * y s = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hc1 : clamp01 1 = 1 := clamp01_of_mem ⟨zero_le_one, le_rfl⟩
      have hcs : clamp01 s = s := clamp01_of_mem ⟨hs.1.le, hs.2.le⟩
      simp [greenK, hc1, hcs, max_eq_left hs.2.le]
    obtain ⟨δ, hδ, hdu⟩ := Metric.continuousAt_iff.mp (hgc.continuousAt (x := 1)) ε hε
    refine ⟨δ, hδ, fun r hr hrd => ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hrlt
    · simp [hε]
    · rw [← greenFn_eq_integral hyi ⟨hr.1, hrlt⟩, hg1, ← hval1]
      exact hdu hrd
  have hcont_all : ContinuousOn (greenFn y) (Ioc 0 1) := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with rfl | hrlt
    · exact hcont_1
    · exact (hd_fn r ⟨hr.1, hrlt⟩).continuousAt.continuousWithinAt
  exact ⟨hd_fn, hd_der, hbds, hcont_all, hg1⟩

private theorem radial_ode_zero {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) {z z' : ℝ → ℝ}
    (hz1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt z (z' r) r)
    (hz2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt z' ((2 / r ^ 2 - μ ^ 2) * z r) r)
    (hzb : ∀ r ∈ Ioo (0 : ℝ) 1, |z r| ≤ M * r ^ 2 ∧ |z' r| ≤ M * r)
    (hz0 : Tendsto (fun r => z r / r ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ r ∈ Ioo (0 : ℝ) 1, z r = 0 := by
  let W : ℝ → ℝ := fun r => r ^ 2 * z' r - 2 * r * z r
  have hW_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W (-μ ^ 2 * r ^ 2 * z r) r := fun r hr => by
    have h1 := (hasDerivAt_pow 2 r).mul (hz2 r hr)
    have h2 := ((hasDerivAt_id r).const_mul 2).mul (hz1 r hr)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id]
    have : r ≠ 0 := hr.1.ne'
    field_simp; ring
  have hQ_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => z s / s ^ 2) (W r / r ^ 4) r :=
    fun r hr => by
      have h := (hz1 r hr).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.1.ne')
      refine h.congr_deriv ?_
      dsimp only [W]; have := hr.1.ne'; field_simp; ring
  have hind : ∀ n : ℕ, ∀ r ∈ Ioo (0 : ℝ) 1,
      |z r / r ^ 2| ≤ M * (μ ^ 2 * r ^ 2) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hr.1), div_le_iff₀ (sq_pos_of_pos hr.1)]
      exact (hzb r hr).1
    | succ n ih =>
      have hW_bd : ∀ t ∈ Ioo (0 : ℝ) 1,
          |W t| ≤ M * μ ^ (2 * n + 2) * t ^ (2 * n + 5) /
            ((2 * (n : ℝ) + 5) * (n.factorial : ℝ)) := fun t ht => by
        have hW_0 : Tendsto W (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (eventually_nhdsWithin_of_forall fun s _ => norm_nonneg _)
            (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) =>
              show ‖W s‖ ≤ if s < 1 then 3 * M * s ^ 3 else ‖W s‖ by
                by_cases hs1 : s < 1
                · rw [if_pos hs1, Real.norm_eq_abs]
                  refine (abs_sub _ _).trans ?_
                  have hb := hzb s ⟨hs, hs1⟩
                  rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hs),
                    abs_of_pos (mul_pos two_pos hs)]
                  nlinarith [mul_le_mul_of_nonneg_left hb.2 (sq_nonneg s),
                    mul_le_mul_of_nonneg_left hb.1 (mul_nonneg two_pos.le hs.le)]
                · simp [hs1]) ?_)
          have hev : (fun s : ℝ => if s < 1 then 3 * M * s ^ 3 else ‖W s‖) =ᶠ[nhdsWithin 0 (Ioi 0)]
              fun s => 3 * M * s ^ 3 := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)] with s (hs : s <
              1)
            simp [hs]
          refine Filter.Tendsto.congr' hev.symm ?_
          have hc : Continuous (fun s : ℝ => 3 * M * s ^ 3) :=
            continuous_const.mul (continuous_pow 3)
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have hz_c : ContinuousOn (fun s => -μ ^ 2 * s ^ 2 * z s) (Ioo 0 t) :=
          ((continuous_const.mul (continuous_pow 2)).continuousOn).mul
            (fun s hs => (hz1 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        have hint : IntegrableOn (fun s => -μ ^ 2 * s ^ 2 * z s) (Ioo 0 t) volume :=
          (integrableOn_const (C := μ ^ 2 * M) (hs := measure_Ioo_lt_top.ne)).mono'
            (hz_c.aestronglyMeasurable measurableSet_Ioo)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
              have hs1 : s < 1 := hs.2.trans ht.2
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hμ),
                abs_of_pos (sq_pos_of_pos hs.1)]
              calc μ ^ 2 * s ^ 2 * |z s| ≤ μ ^ 2 * s ^ 2 * (M * s ^ 2) :=
                    mul_le_mul_of_nonneg_left (hzb s ⟨hs.1, hs1⟩).1 (by positivity)
                _ = (μ ^ 2 * M) * s ^ 4 := by ring
                _ ≤ μ ^ 2 * M := mul_le_of_le_one_right (by positivity)
                    (pow_le_one₀ hs.1.le hs1.le)))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
          (fun s hs => hW_d s ⟨hs.1, hs.2.trans ht.2⟩)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr hint)
          hW_0 ((hW_d t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [sub_zero, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [← hftc]
        let K0 : ℝ := M * μ ^ (2 * n + 2) / (n.factorial : ℝ)
        have hdom_i : IntegrableOn (fun s : ℝ => K0 * s ^ (2 * n + 4)) (Ioo 0 t) volume :=
          (((continuous_const.mul (continuous_pow (2 * n + 4))).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
        calc |∫ s in Ioo 0 t, -μ ^ 2 * s ^ 2 * z s|
            ≤ ∫ s in Ioo 0 t, ‖-μ ^ 2 * s ^ 2 * z s‖ := by
              exact abs_integral_le_integral_abs
          _ ≤ ∫ s in Ioo 0 t, K0 * s ^ (2 * n + 4) :=
              setIntegral_mono_on hint.norm hdom_i measurableSet_Ioo fun s hs => by
                have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
                have hih := ih s hs'
                rw [abs_div, abs_of_pos (sq_pos_of_pos hs.1),
                  div_le_iff₀ (sq_pos_of_pos hs.1)] at hih
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
                  abs_of_pos (sq_pos_of_pos hμ), abs_of_pos (sq_pos_of_pos hs.1)]
                calc μ ^ 2 * s ^ 2 * |z s|
                    ≤ μ ^ 2 * s ^ 2 * (M * (μ ^ 2 * s ^ 2) ^ n / (n.factorial : ℝ) * s ^ 2) :=
                      mul_le_mul_of_nonneg_left hih (by positivity)
                  _ = K0 * s ^ (2 * n + 4) := by
                      dsimp only [K0]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          _ = M * μ ^ (2 * n + 2) * t ^ (2 * n + 5) /
                ((2 * (n : ℝ) + 5) * (n.factorial : ℝ)) := by
              rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le ht.1.le]
              have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun s : ℝ => s ^ (2 * n + 5) / (2 * (n : ℝ) + 5))
                (f' := fun s : ℝ => s ^ (2 * n + 4))
                (fun s _ => by
                  have h := (hasDerivAt_pow (2 * n + 5) s).div_const (2 * (n : ℝ) + 5)
                  refine h.congr_deriv ?_
                  have hne : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
                  push_cast; field_simp)
                ((continuous_pow (2 * n + 4)).intervalIntegrable 0 t)
              rw [hp, zero_pow (by omega), zero_div, sub_zero]
              dsimp only [K0]; field_simp
      intro r hr
      let K1 : ℝ := M * μ ^ (2 * n + 2) / ((2 * (n : ℝ) + 5) * (n.factorial : ℝ))
      have hQd_bd : ∀ t ∈ Ioo (0 : ℝ) r, |W t / t ^ 4| ≤ K1 * t ^ (2 * n + 1) := fun t ht => by
        rw [abs_div, abs_of_pos (pow_pos ht.1 4), div_le_iff₀ (pow_pos ht.1 4)]
        refine (hW_bd t ⟨ht.1, ht.2.trans hr.2⟩).trans (le_of_eq ?_)
        dsimp only [K1]
        rw [show t ^ (2 * n + 5) = t ^ (2 * n + 1) * t ^ 4 by ring]; ring
      have hQc : ContinuousOn (fun t => W t / t ^ 4) (Ioo 0 r) :=
        fun t ht => ((hW_d t ⟨ht.1, ht.2.trans hr.2⟩).continuousAt.div
          ((continuous_pow 4).continuousAt) (pow_ne_zero 4 ht.1.ne')).continuousWithinAt
      have hdom_i : IntegrableOn (fun t : ℝ => K1 * t ^ (2 * n + 1)) (Ioo 0 r) volume :=
        (((continuous_const.mul (continuous_pow (2 * n + 1))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self)
      have hint : IntegrableOn (fun t => W t / t ^ 4) (Ioo 0 r) volume :=
        hdom_i.mono' (hQc.aestronglyMeasurable measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => by
            rw [Real.norm_eq_abs]; exact hQd_bd t ht))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
        (fun t ht => hQ_d t ⟨ht.1, ht.2.trans hr.2⟩)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr hint)
        hz0 ((hQ_d r hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [sub_zero, intervalIntegral.integral_of_le hr.1.le,
        integral_Ioc_eq_integral_Ioo] at hftc
      rw [← hftc]
      calc |∫ t in Ioo 0 r, W t / t ^ 4|
          ≤ ∫ t in Ioo 0 r, ‖W t / t ^ 4‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo 0 r, K1 * t ^ (2 * n + 1) :=
            setIntegral_mono_on hint.norm hdom_i measurableSet_Ioo fun t ht => by
              rw [Real.norm_eq_abs]; exact hQd_bd t ht
        _ = K1 * (r ^ (2 * n + 2) / (2 * (n : ℝ) + 2)) := by
            rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hr.1.le]
            have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ => t ^ (2 * n + 2) / (2 * (n : ℝ) + 2))
              (f' := fun t : ℝ => t ^ (2 * n + 1))
              (fun t _ => by
                have h := (hasDerivAt_pow (2 * n + 2) t).div_const (2 * (n : ℝ) + 2)
                refine h.congr_deriv ?_
                have hne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
                push_cast; field_simp)
              ((continuous_pow (2 * n + 1)).intervalIntegrable 0 r)
            rw [hp, zero_pow (by omega), zero_div, sub_zero]
        _ = M * (μ ^ 2 * r ^ 2) ^ (n + 1) /
              ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 5) * (n.factorial : ℝ)) := by
            dsimp only [K1]; rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; field_simp; ring
        _ ≤ M * (μ ^ 2 * r ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            refine div_le_div_of_nonneg_left (by positivity)
              (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
  intro r hr
  have ht0 : Tendsto (fun n : ℕ => M * (μ ^ 2 * r ^ 2) ^ n / (n.factorial : ℝ))
      atTop (nhds 0) := by
    simpa [mul_div_assoc] using
      ((Real.summable_pow_div_factorial (μ ^ 2 * r ^ 2)).tendsto_atTop_zero.const_mul M)
  have h0 : |z r / r ^ 2| = 0 := le_antisymm
    (ge_of_tendsto ht0 (Eventually.of_forall fun n => hind n r hr)) (abs_nonneg _)
  exact (div_eq_zero_iff.mp (abs_eq_zero.mp h0)).resolve_right (pow_ne_zero 2 hr.1.ne')

private theorem radEig1D_ode_and_bds {μ : ℝ} (hμ : 0 < μ) :
    ∃ (eFn' : ℝ → ℝ) (Ce : ℝ), 0 ≤ Ce ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (radEig1D μ) (eFn' r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt eFn' ((2 / r ^ 2 - μ ^ 2) * radEig1D μ r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, |radEig1D μ r| ≤ Ce * r ^ 2 ∧ |eFn' r| ≤ Ce * r) ∧
      Tendsto (fun r => radEig1D μ r / r ^ 2) (nhdsWithin 0 (Ioi 0))
        (nhds (-(1 / 3) * μ ^ 3)) := by
  let eFn : ℝ → ℝ := radEig1D μ
  let eFn' : ℝ → ℝ := fun r =>
    -μ ^ 2 * Real.sin (μ * r) - μ * Real.cos (μ * r) / r + Real.sin (μ * r) / r ^ 2
  have he_d1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt eFn (eFn' r) r := fun r hr => by
    have h1 := ((Real.hasDerivAt_cos (μ * r)).comp r
      ((hasDerivAt_id r).const_mul μ)).const_mul μ
    have h2 := ((Real.hasDerivAt_sin (μ * r)).comp r
      ((hasDerivAt_id r).const_mul μ)).div (hasDerivAt_id r) hr.1.ne'
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [eFn']; have := hr.1.ne'; simp only [Function.comp_apply, id]; field_simp; ring
  have he_d2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt eFn' ((2 / r ^ 2 - μ ^ 2) * eFn r) r := fun r hr =>
    by
    have h1 := ((Real.hasDerivAt_sin (μ * r)).comp r
      ((hasDerivAt_id r).const_mul μ)).const_mul (-μ ^ 2)
    have h2 := (((Real.hasDerivAt_cos (μ * r)).comp r
      ((hasDerivAt_id r).const_mul μ)).const_mul μ).div (hasDerivAt_id r) hr.1.ne'
    have h3 := ((Real.hasDerivAt_sin (μ * r)).comp r
      ((hasDerivAt_id r).const_mul μ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.1.ne')
    refine ((h1.sub h2).add h3).congr_deriv ?_
    dsimp only [eFn, radEig1D]; have := hr.1.ne'; simp only [Function.comp_apply,
      id]; field_simp; ring
  have he_series : ∀ r ∈ Ioo (0 : ℝ) 1,
      eFn r = -μ ^ 3 * r ^ 2 * radH (μ ^ 2 * r ^ 2) ∧
      eFn' r = -2 * μ ^ 3 * r * radH (μ ^ 2 * r ^ 2) -
        2 * μ ^ 5 * r ^ 3 * radH1 (μ ^ 2 * r ^ 2) := fun r hr => by
    have heq : ∀ s ∈ Ioo (0 : ℝ) 1, eFn s = -μ ^ 3 * s ^ 2 * radH (μ ^ 2 * s ^ 2) := fun s hs => by
      have := radH_sq_eq_radEig1D hμ hs.1
      change -μ ^ 3 * radH (μ ^ 2 * s ^ 2) = eFn s / s ^ 2 at this
      rw [eq_div_iff (pow_ne_zero 2 hs.1.ne')] at this; linarith
    refine ⟨heq r hr, ?_⟩
    have hd_rhs : HasDerivAt (fun s => -μ ^ 3 * s ^ 2 * radH (μ ^ 2 * s ^ 2))
        (-2 * μ ^ 3 * r * radH (μ ^ 2 * r ^ 2) -
          2 * μ ^ 5 * r ^ 3 * radH1 (μ ^ 2 * r ^ 2)) r := by
      have ha := (hasDerivAt_pow 2 r).const_mul (-μ ^ 3)
      have hb := (hasDerivAt_radHG 0 (μ ^ 2 * r ^ 2)).comp r
        ((hasDerivAt_pow 2 r).const_mul (μ ^ 2))
      exact (ha.mul hb).congr_deriv (by dsimp only [radH, radH1, Function.comp_apply]; ring)
    have hev : eFn =ᶠ[nhds r] fun s => -μ ^ 3 * s ^ 2 * radH (μ ^ 2 * s ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs; exact heq s hs
    exact (he_d1 r hr).unique (hd_rhs.congr_of_eventuallyEq hev)
  obtain ⟨MH0, hMH0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (μ ^ 2)) (contDiff_radHG 0).continuous.continuousOn
  obtain ⟨MH1, hMH1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (μ ^ 2)) (contDiff_radHG 1).continuous.continuousOn
  let Ce : ℝ := (2 * μ ^ 3 + 2 * μ ^ 5) * (max MH0 0 + max MH1 0)
  have he_bds : ∀ r ∈ Ioo (0 : ℝ) 1, |eFn r| ≤ Ce * r ^ 2 ∧ |eFn' r| ≤ Ce * r := fun r hr => by
    have hs_mem : μ ^ 2 * r ^ 2 ∈ Icc (0 : ℝ) (μ ^ 2) :=
      ⟨by positivity, mul_le_of_le_one_right (sq_nonneg μ) (pow_le_one₀ hr.1.le hr.2.le)⟩
    have hb0 : |radH (μ ^ 2 * r ^ 2)| ≤ max MH0 0 :=
      le_trans (by simpa [radH, Real.norm_eq_abs] using hMH0 _ hs_mem) (le_max_left _ _)
    have hb1 : |radH1 (μ ^ 2 * r ^ 2)| ≤ max MH1 0 :=
      le_trans (by simpa [radH1, Real.norm_eq_abs] using hMH1 _ hs_mem) (le_max_left _ _)
    obtain ⟨h1, h2⟩ := he_series r hr
    constructor
    · rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos (pow_pos hμ 3),
        abs_of_pos (sq_pos_of_pos hr.1)]
      have hM : max MH0 0 ≤ max MH0 0 + max MH1 0 := le_add_of_nonneg_right (le_max_right _ _)
      have hμle : μ ^ 3 ≤ 2 * μ ^ 3 + 2 * μ ^ 5 := by linarith [pow_pos hμ 3, pow_pos hμ 5]
      calc μ ^ 3 * r ^ 2 * |radH (μ ^ 2 * r ^ 2)|
          = (μ ^ 3 * |radH (μ ^ 2 * r ^ 2)|) * r ^ 2 := by ring
        _ ≤ ((2 * μ ^ 3 + 2 * μ ^ 5) * (max MH0 0 + max MH1 0)) * r ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hμle (hb0.trans hM) (abs_nonneg _)
                (add_nonneg (mul_nonneg two_pos.le (pow_nonneg hμ.le 3))
                  (mul_nonneg two_pos.le (pow_nonneg hμ.le 5))))
              (sq_nonneg r)
    · rw [h2]
      have h2m3 : (0 : ℝ) < 2 * μ ^ 3 := mul_pos two_pos (pow_pos hμ 3)
      have h2m5 : (0 : ℝ) < 2 * μ ^ 5 := mul_pos two_pos (pow_pos hμ 5)
      have hr3 : r ^ 3 ≤ r := by
        calc r ^ 3 = r * r ^ 2 := by ring
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1.le hr.2.le) hr.1.le
          _ = r := mul_one r
      have hM0 : max MH0 0 ≤ max MH0 0 + max MH1 0 := le_add_of_nonneg_right (le_max_right _ _)
      have hM1 : max MH1 0 ≤ max MH0 0 + max MH1 0 := le_add_of_nonneg_left (le_max_right _ _)
      have ha : |-2 * μ ^ 3 * r * radH (μ ^ 2 * r ^ 2)| ≤
          2 * μ ^ 3 * (max MH0 0 + max MH1 0) * r := by
        rw [show -2 * μ ^ 3 * r * radH (μ ^ 2 * r ^ 2) =
          -(2 * μ ^ 3 * r * radH (μ ^ 2 * r ^ 2)) by ring,
          abs_neg, abs_mul, abs_mul, abs_of_pos h2m3, abs_of_pos hr.1]
        calc 2 * μ ^ 3 * r * |radH (μ ^ 2 * r ^ 2)|
            ≤ 2 * μ ^ 3 * r * (max MH0 0 + max MH1 0) :=
              mul_le_mul_of_nonneg_left (hb0.trans hM0) (mul_nonneg h2m3.le hr.1.le)
          _ = 2 * μ ^ 3 * (max MH0 0 + max MH1 0) * r := by ring
      have hb : |2 * μ ^ 5 * r ^ 3 * radH1 (μ ^ 2 * r ^ 2)| ≤
          2 * μ ^ 5 * (max MH0 0 + max MH1 0) * r := by
        rw [abs_mul, abs_mul, abs_of_pos h2m5, abs_of_pos (pow_pos hr.1 3)]
        calc 2 * μ ^ 5 * r ^ 3 * |radH1 (μ ^ 2 * r ^ 2)|
            ≤ 2 * μ ^ 5 * r * (max MH0 0 + max MH1 0) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr3 h2m5.le) (hb1.trans hM1)
                (abs_nonneg _) (mul_nonneg h2m5.le hr.1.le)
          _ = 2 * μ ^ 5 * (max MH0 0 + max MH1 0) * r := by ring
      exact (abs_sub _ _).trans ((add_le_add ha hb).trans_eq (by dsimp only [Ce]; ring))
  have he_lim : Tendsto (fun r => eFn r / r ^ 2) (nhdsWithin 0 (Ioi 0))
      (nhds (-(1 / 3) * μ ^ 3)) := by
    have hc : Continuous (fun r : ℝ => -μ ^ 3 * radH (μ ^ 2 * r ^ 2)) :=
      continuous_const.mul ((contDiff_radHG 0).continuous.comp
        (continuous_const.mul (continuous_pow 2)))
    have ht : Tendsto (fun r : ℝ => -μ ^ 3 * radH (μ ^ 2 * r ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds (-(1 / 3) * μ ^ 3)) := by
      have := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      rw [show -μ ^ 3 * radH 0 = -(1 / 3) * μ ^ 3 by rw [radH_zero]; ring] at this
      exact this
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact radH_sq_eq_radEig1D hμ hr
  exact ⟨eFn', Ce, by dsimp only [Ce]; positivity, he_d1, he_d2, he_bds, he_lim⟩

private theorem greenOp_eigvec_bootstrap {lam : ℝ} {f : L2I} (hf : f ≠ 0)
    (heig : greenOp f = lam • f) :
    ∃ (y : ℝ → ℝ) (C2 : ℝ), lam ≠ 0 ∧ 0 ≤ C2 ∧ (f : ℝ → ℝ) =ᵐ[muI] y ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, y r = lam⁻¹ * greenFn y r) ∧
      ContinuousOn y (Ioc 0 1) ∧ (∀ r ∈ Ioc (0 : ℝ) 1, |y r| ≤ C2 * r ^ 2) := by
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  have hlam_ne : lam ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at heig; exact hf (greenOp_injective heig)
  have hfi : Integrable (f : ℝ → ℝ) muI := (Lp.memLp f).integrable one_le_two
  let y : ℝ → ℝ := fun r => lam⁻¹ * greenFn (f : ℝ → ℝ) r
  have hf_ae_y : (f : ℝ → ℝ) =ᵐ[muI] y := by
    have h1 : (greenOp f : ℝ → ℝ) =ᵐ[muI] fun r => lam * (f : ℝ → ℝ) r := by
      rw [heig]
      filter_upwards [Lp.coeFn_smul lam f] with r hr
      rw [hr, Pi.smul_apply, smul_eq_mul]
    filter_upwards [(greenOp_raw_memLp f).coeFn_toLp, h1, ae_restrict_mem measurableSet_Ioo]
      with r hr1 hr2 hrm
    have hgf : lam * (f : ℝ → ℝ) r = greenFn (f : ℝ → ℝ) r := by
      rw [← greenFn_eq_integral hfi hrm, ← hr1]; exact hr2.symm
    dsimp only [y]; rw [← hgf, inv_mul_cancel_left₀ hlam_ne]
  have hy_eq : ∀ r ∈ I01, y r = lam⁻¹ * greenFn y r := fun r hr => by
    dsimp only [y, greenFn]; congr 3
    · change (∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * (f : ℝ → ℝ) s) =
        ∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * y s
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioo r 1)), (f : ℝ → ℝ) s = y s :=
        ae_mono (Measure.restrict_mono (show Ioo r 1 ⊆ I01 from fun s hs => ⟨hr.1.trans hs.1,
          hs.2⟩) le_rfl) hf_ae_y
      exact integral_congr_ae (by filter_upwards [h1] with s hs; rw [hs])
    · change (∫ s in Ioo 0 r, s ^ 2 * (f : ℝ → ℝ) s) = ∫ s in Ioo 0 r, s ^ 2 * y s
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 r)), (f : ℝ → ℝ) s = y s :=
        ae_mono (Measure.restrict_mono (show Ioo 0 r ⊆ I01 from fun s hs => ⟨hs.1,
          hs.2.trans hr.2⟩) le_rfl) hf_ae_y
      exact integral_congr_ae (by filter_upwards [h1] with s hs; rw [hs])
  let C1 : ℝ := |lam⁻¹| * (‖f‖ + 1)
  have hy_32 : ∀ r ∈ I01, |y r| ≤ C1 * (r * Real.sqrt r) := fun r ⟨hr0, hr1⟩ => by
    have hA : |∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * (f : ℝ → ℝ) s| ≤ ‖f‖ / Real.sqrt r := by
      have hsub : Ioo r 1 ⊆ I01 := fun s hs => ⟨hr0.trans hs.1, hs.2⟩
      have hkm : MemLp (fun s => (Ioo r 1).indicator (fun t => t⁻¹ - t ^ 2) s) 2 muI :=
        MemLp.of_bound
          (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            (((continuousOn_inv₀.mono fun s (hs : s ∈ Ioo r 1) => (hr0.trans hs.1).ne').sub
              (continuous_pow 2).continuousOn).aestronglyMeasurable measurableSet_Ioo)).restrict)
          (r⁻¹) (ae_of_all _ fun s => by
            by_cases hs : s ∈ Ioo r 1
            · have hsp : 0 < s := hr0.trans hs.1
              have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
                sub_nonneg.mpr ((pow_le_one₀ hsp.le hs.2.le).trans (one_le_inv₀ hsp |>.mpr
                  hs.2.le))
              rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg hnn]
              exact (sub_le_self _ (sq_nonneg s)).trans (inv_anti₀ hr0 hs.1.le)
            · simp [hs, hr0.le])
      have hkn : ‖hkm.toLp _‖ ≤ 1 / Real.sqrt r := by
        have hsq : ‖hkm.toLp _‖ ^ 2 ≤ (1 / Real.sqrt r) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : ∫ s, inner ℝ (((hkm.toLp _) : ℝ → ℝ) s) (((hkm.toLp _) : ℝ → ℝ) s) ∂muI =
              ∫ s in Ioo r 1, (s⁻¹ - s ^ 2) ^ 2 := by
            trans ∫ s in I01, (Ioo r 1).indicator (fun t => (t⁻¹ - t ^ 2) ^ 2) s
            · refine integral_congr_ae ?_
              filter_upwards [hkm.coeFn_toLp] with s hs
              rw [RCLike.inner_apply, conj_trivial, hs]
              by_cases hsr : s ∈ Ioo r 1 <;> simp [hsr, sq]
            · rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                inter_eq_self_of_subset_left hsub]
          rw [hc]
          calc ∫ s in Ioo r 1, (s⁻¹ - s ^ 2) ^ 2
              ≤ ∫ s in Ioo r 1, (s⁻¹) ^ 2 := setIntegral_mono_on
                  ((((continuousOn_inv₀.mono fun s (hs : s ∈ Icc r 1) =>
                    (lt_of_lt_of_le hr0 hs.1).ne').sub (continuous_pow 2).continuousOn).pow 2
                      ).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
                  ((((continuousOn_inv₀.mono fun s (hs : s ∈ Icc r 1) =>
                    (lt_of_lt_of_le hr0 hs.1).ne').pow 2).integrableOn_compact
                      isCompact_Icc).mono_set Ioo_subset_Icc_self)
                  measurableSet_Ioo fun s hs => by
                    have hsp : 0 < s := hr0.trans hs.1
                    have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
                      sub_nonneg.mpr ((pow_le_one₀ hsp.le hs.2.le).trans
                        (one_le_inv₀ hsp |>.mpr hs.2.le))
                    exact pow_le_pow_left₀ hnn (by linarith [sq_nonneg s]) 2
            _ = r⁻¹ - 1 := by
                rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr1.le]
                have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (f := fun s : ℝ => -s⁻¹) (f' := fun s : ℝ => (s⁻¹) ^ 2)
                  (fun s hs => by
                    rw [uIcc_of_le hr1.le] at hs
                    have h := (hasDerivAt_inv (lt_of_lt_of_le hr0 hs.1).ne').neg
                    exact h.congr_deriv (by ring))
                  (((continuousOn_inv₀.mono fun s hs => by
                    rw [uIcc_of_le hr1.le] at hs
                    exact (lt_of_lt_of_le hr0 hs.1).ne').pow 2).intervalIntegrable)
                rw [hftc]; ring
            _ ≤ (1 / Real.sqrt r) ^ 2 := by
                rw [one_div, inv_pow, Real.sq_sqrt hr0.le]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hinn : @inner ℝ L2I _ (hkm.toLp _) f =
          ∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * (f : ℝ → ℝ) s := by
        rw [integral_Ioc_eq_integral_Ioo, L2.inner_def]
        trans ∫ s in I01, (Ioo r 1).indicator (fun t => (t⁻¹ - t ^ 2) * (f : ℝ → ℝ) t) s
        · refine integral_congr_ae ?_
          filter_upwards [hkm.coeFn_toLp] with s hs
          change ((f : ℝ → ℝ) s) * (((hkm.toLp _) : ℝ → ℝ) s) = _
          rw [hs]; by_cases hsr : s ∈ Ioo r 1 <;> simp [hsr, mul_comm]
        · rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left hsub]
      rw [← hinn]
      calc |@inner ℝ L2I _ (hkm.toLp _) f| ≤ ‖hkm.toLp _‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 / Real.sqrt r) * ‖f‖ := mul_le_mul_of_nonneg_right hkn (norm_nonneg f)
        _ = ‖f‖ / Real.sqrt r := by ring
    have hB : |∫ s in Ioo 0 r, s ^ 2 * (f : ℝ → ℝ) s| ≤ ‖f‖ * (r ^ 2 * Real.sqrt r) := by
      have hsub : Ioo 0 r ⊆ I01 := fun s hs => ⟨hs.1, hs.2.trans hr1⟩
      have hkm : MemLp (fun s => (Ioo 0 r).indicator (fun t => t ^ 2) s) 2 muI :=
        MemLp.of_bound (((continuous_pow 2).aestronglyMeasurable).indicator measurableSet_Ioo)
          (r ^ 2) (ae_of_all _ fun s => by
            by_cases hs : s ∈ Ioo 0 r
            · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hs.1)]
              exact pow_le_pow_left₀ hs.1.le hs.2.le 2
            · simp [hs, sq_nonneg r])
      have hkn : ‖hkm.toLp _‖ ≤ r ^ 2 * Real.sqrt r := by
        have hsq : ‖hkm.toLp _‖ ^ 2 ≤ (r ^ 2 * Real.sqrt r) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : ∫ s, inner ℝ (((hkm.toLp _) : ℝ → ℝ) s) (((hkm.toLp _) : ℝ → ℝ) s) ∂muI =
              ∫ s in Ioo 0 r, s ^ 4 := by
            trans ∫ s in I01, (Ioo 0 r).indicator (fun t => t ^ 4) s
            · refine integral_congr_ae ?_
              filter_upwards [hkm.coeFn_toLp] with s hs
              by_cases hsr : s ∈ Ioo 0 r
              · simp [hs, hsr]; ring
              · simp [hs, hsr]
            · rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub]
          rw [hc]
          calc ∫ s in Ioo 0 r, s ^ 4 ≤ ∫ _ in Ioo 0 r, r ^ 4 :=
                setIntegral_mono_on
                  (((continuous_pow 4).continuousOn.integrableOn_compact isCompact_Icc).mono_set
                    Ioo_subset_Icc_self)
                  (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
                  fun s hs => pow_le_pow_left₀ hs.1.le hs.2.le 4
            _ = (r ^ 2 * Real.sqrt r) ^ 2 := by
                rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
                  ENNReal.toReal_ofReal hr0.le, smul_eq_mul, mul_pow, Real.sq_sqrt hr0.le]; ring
        exact le_of_sq_le_sq hsq (by positivity)
      have hinn : @inner ℝ L2I _ (hkm.toLp _) f = ∫ s in Ioo 0 r, s ^ 2 * (f : ℝ → ℝ) s := by
        rw [L2.inner_def]
        trans ∫ s in I01, (Ioo 0 r).indicator (fun t => t ^ 2 * (f : ℝ → ℝ) t) s
        · refine integral_congr_ae ?_
          filter_upwards [hkm.coeFn_toLp] with s hs
          change ((f : ℝ → ℝ) s) * (((hkm.toLp _) : ℝ → ℝ) s) = _
          rw [hs]; by_cases hsr : s ∈ Ioo 0 r <;> simp [hsr, mul_comm]
        · rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left hsub]
      rw [← hinn]
      calc |@inner ℝ L2I _ (hkm.toLp _) f| ≤ ‖hkm.toLp _‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ (r ^ 2 * Real.sqrt r) * ‖f‖ := mul_le_mul_of_nonneg_right hkn (norm_nonneg f)
        _ = ‖f‖ * (r ^ 2 * Real.sqrt r) := mul_comm _ _
    have hnn_inv : 0 ≤ r⁻¹ - r ^ 2 :=
      sub_nonneg.mpr ((pow_le_one₀ hr0.le hr1.le).trans (one_le_inv₀ hr0 |>.mpr hr1.le))
    have hgf : |greenFn (f : ℝ → ℝ) r| ≤ ‖f‖ * (r * Real.sqrt r) := by
      unfold greenFn
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) * r ^ 2),
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hnn_inv)]
      have h1 : (1 / 3) * r ^ 2 * |∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * (f : ℝ → ℝ) s| ≤
          (1 / 3) * ‖f‖ * (r * Real.sqrt r) := by
        calc _ ≤ (1 / 3) * r ^ 2 * (‖f‖ / Real.sqrt r) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
          _ = (1 / 3) * ‖f‖ * (r * Real.sqrt r) := by
              have hrt : (Real.sqrt r) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
              field_simp; rw [Real.sq_sqrt hr0.le]
      have h2 : (1 / 3) * (r⁻¹ - r ^ 2) * |∫ s in Ioo 0 r, s ^ 2 * (f : ℝ → ℝ) s| ≤
          (1 / 3) * ‖f‖ * (r * Real.sqrt r) := by
        calc _ ≤ (1 / 3) * r⁻¹ * (‖f‖ * (r ^ 2 * Real.sqrt r)) :=
              mul_le_mul (by linarith [sq_nonneg r]) hB (abs_nonneg _) (by positivity)
          _ = (1 / 3) * ‖f‖ * (r * Real.sqrt r) := by have := hr0.ne'; field_simp
      nlinarith [mul_nonneg (norm_nonneg f) (mul_nonneg hr0.le (Real.sqrt_nonneg r))]
    dsimp only [y, C1]
    rw [abs_mul]
    calc |lam⁻¹| * |greenFn (f : ℝ → ℝ) r|
        ≤ |lam⁻¹| * (‖f‖ * (r * Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left hgf (abs_nonneg _)
      _ ≤ |lam⁻¹| * ((‖f‖ + 1) * (r * Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (abs_nonneg _)
      _ = |lam⁻¹| * (‖f‖ + 1) * (r * Real.sqrt r) := by ring
  let C2 : ℝ := |lam⁻¹| * C1
  have hy_quad : ∀ r ∈ Ioc (0 : ℝ) 1, |y r| ≤ C2 * r ^ 2 := fun r ⟨hr0, hr1⟩ => by
    rcases eq_or_lt_of_le hr1 with rfl | hrlt
    · simp only [y, greenFn, Ioc_self, setIntegral_empty, mul_zero, zero_mul, add_zero,
        inv_one, one_pow, sub_self, abs_zero, one_pow, mul_one]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))
    · rw [hy_eq r ⟨hr0, hrlt⟩, abs_mul]
      have hA : |∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * y s| ≤ C1 := by
        rw [integral_Ioc_eq_integral_Ioo]
        have hint : IntegrableOn (fun s => (s⁻¹ - s ^ 2) * (f : ℝ → ℝ) s) (Ioo r 1) volume := by
          refine ((hfi.mono_measure (Measure.restrict_mono
            (show Ioo r 1 ⊆ I01 from fun s hs => ⟨hr0.trans hs.1,
              hs.2⟩) le_rfl)).norm.const_mul r⁻¹).mono'
            ((((continuousOn_inv₀.mono fun s (hs : s ∈ Ioo r 1) => (hr0.trans hs.1).ne').sub
              (continuous_pow 2).continuousOn).aestronglyMeasurable measurableSet_Ioo).mul
                (hfi.aestronglyMeasurable.mono_measure
                  (Measure.restrict_mono (show Ioo r 1 ⊆ I01 from fun s hs => ⟨hr0.trans hs.1,
                    hs.2⟩) le_rfl)))
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
              have hsp : 0 < s := hr0.trans hs.1
              have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
                sub_nonneg.mpr ((pow_le_one₀ hsp.le hs.2.le).trans (one_le_inv₀ hsp |>.mpr
                  hs.2.le))
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_right ((sub_le_self _ (sq_nonneg s)).trans
                (inv_anti₀ hr0 hs.1.le)) (abs_nonneg _)))
        have hint_y : IntegrableOn (fun s => (s⁻¹ - s ^ 2) * y s) (Ioo r 1) volume :=
          hint.congr (by
            filter_upwards [ae_mono (Measure.restrict_mono
              (show Ioo r 1 ⊆ I01 from fun s hs => ⟨hr0.trans hs.1,
                hs.2⟩) le_rfl) hf_ae_y] with s hs
            rw [hs])
        calc |∫ s in Ioo r 1, (s⁻¹ - s ^ 2) * y s|
            ≤ ∫ s in Ioo r 1, ‖(s⁻¹ - s ^ 2) * y s‖ := by
              exact abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioo r 1, C1 := setIntegral_mono_on hint_y.norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs => by
                have hsp : 0 < s := hr0.trans hs.1
                have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
                  sub_nonneg.mpr ((pow_le_one₀ hsp.le hs.2.le).trans
                    (one_le_inv₀ hsp |>.mpr hs.2.le))
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
                calc (s⁻¹ - s ^ 2) * |y s| ≤ s⁻¹ * (C1 * (s * Real.sqrt s)) :=
                      mul_le_mul (by linarith [sq_nonneg s]) (hy_32 s ⟨hsp, hs.2⟩)
                        (abs_nonneg _) (inv_nonneg.mpr hsp.le)
                  _ = C1 * Real.sqrt s := by have := hsp.ne'; field_simp
                  _ ≤ C1 := mul_le_of_le_one_right (by dsimp [C1]; positivity)
                      (Real.sqrt_le_one.mpr hs.2.le)
          _ ≤ C1 := by
              rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hrlt.le), smul_eq_mul]
              exact mul_le_of_le_one_left (by dsimp [C1]; positivity) (by linarith)
      have hB : |∫ s in Ioo 0 r, s ^ 2 * y s| ≤ C1 * r ^ 3 := by
        have hint : IntegrableOn (fun s => s ^ 2 * (f : ℝ → ℝ) s) (Ioo 0 r) volume :=
          ((hfi.mono_measure (Measure.restrict_mono (show Ioo 0 r ⊆ I01 from fun s hs => ⟨hs.1,
            hs.2.trans hrlt⟩) le_rfl)).norm).mono'
            ((continuous_pow 2).aestronglyMeasurable.mul
              (hfi.aestronglyMeasurable.mono_measure (Measure.restrict_mono
                (show Ioo 0 r ⊆ I01 from fun s hs => ⟨hs.1, hs.2.trans hrlt⟩) le_rfl)))
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hs.1)]
              exact mul_le_of_le_one_left (abs_nonneg _)
                (pow_le_one₀ hs.1.le (hs.2.trans hrlt).le)))
        have hint_y : IntegrableOn (fun s => s ^ 2 * y s) (Ioo 0 r) volume :=
          hint.congr (by
            filter_upwards [ae_mono (Measure.restrict_mono (show Ioo 0 r ⊆ I01 from fun s hs =>
              ⟨hs.1, hs.2.trans hrlt⟩) le_rfl) hf_ae_y] with s hs
            rw [hs])
        calc |∫ s in Ioo 0 r, s ^ 2 * y s|
            ≤ ∫ s in Ioo 0 r, ‖s ^ 2 * y s‖ := by
              exact abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioo 0 r, C1 * r ^ 2 := setIntegral_mono_on hint_y.norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hs.1)]
                have hrt : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr (hs.2.trans hrlt).le
                have hs1 : s ≤ 1 := (hs.2.trans hrlt).le
                calc s ^ 2 * |y s| ≤ s ^ 2 * (C1 * (s * Real.sqrt s)) :=
                      mul_le_mul_of_nonneg_left (hy_32 s ⟨hs.1, hs.2.trans hrlt⟩) (sq_nonneg s)
                  _ = C1 * s ^ 2 * (s * Real.sqrt s) := by ring
                  _ ≤ C1 * s ^ 2 * 1 := mul_le_mul_of_nonneg_left
                      (mul_le_one₀ hs1 (Real.sqrt_nonneg s) hrt)
                      (by dsimp [C1]; positivity)
                  _ ≤ C1 * r ^ 2 := by
                      rw [mul_one]; exact mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hs.1.le hs.2.le 2) (by dsimp [C1]; positivity)
          _ = C1 * r ^ 3 := by
              rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
                ENNReal.toReal_ofReal hr0.le, smul_eq_mul]; ring
      have hnn_inv : 0 ≤ r⁻¹ - r ^ 2 :=
        sub_nonneg.mpr ((pow_le_one₀ hr0.le hrlt.le).trans (one_le_inv₀ hr0 |>.mpr hrlt.le))
      unfold greenFn
      have hgf : |(1 / 3) * r ^ 2 * (∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * y s) +
          (1 / 3) * (r⁻¹ - r ^ 2) * (∫ s in Ioo 0 r, s ^ 2 * y s)| ≤ C1 * r ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) * r ^ 2),
          abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hnn_inv)]
        have h1 : (1 / 3) * r ^ 2 * |∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * y s| ≤
            (1 / 3) * C1 * r ^ 2 := by
          have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (1 / 3) * r ^ 2)
          linarith
        have h2 : (1 / 3) * (r⁻¹ - r ^ 2) * |∫ s in Ioo 0 r, s ^ 2 * y s| ≤
            (1 / 3) * C1 * r ^ 2 := by
          calc _ ≤ (1 / 3) * r⁻¹ * (C1 * r ^ 3) :=
                mul_le_mul (by linarith [sq_nonneg r]) hB (abs_nonneg _) (by positivity)
            _ = (1 / 3) * C1 * r ^ 2 := by have := hr0.ne'; field_simp
        have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
        nlinarith [mul_nonneg hC1_nn (sq_nonneg r)]
      calc |lam⁻¹| * _ ≤ |lam⁻¹| * (C1 * r ^ 2) := mul_le_mul_of_nonneg_left hgf (abs_nonneg _)
        _ = C2 * r ^ 2 := by dsimp [C2]; ring
  have hy_eq_ioc : ∀ r ∈ Ioc (0 : ℝ) 1, y r = lam⁻¹ * greenFn y r := fun r hr => by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · simp [y, greenFn]
    · exact hy_eq r ⟨hr.1, hlt⟩
  have hy_cont : ContinuousOn y (Ioc 0 1) := by
    have hgc : Continuous (fun r => lam⁻¹ * ∫ s in I01, greenK r s * (f : ℝ → ℝ) s) :=
      continuous_const.mul (continuous_of_dominated
        (fun r => ((greenK_continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable.mul
          hfi.aestronglyMeasurable))
        (fun r => ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenK_bounds r s).1]
          exact mul_le_mul_of_nonneg_right (greenK_bounds r s).2.2 (abs_nonneg _))
        (hfi.norm.const_mul (1 / 3))
        (ae_of_all _ fun s =>
          (greenK_continuous.comp (Continuous.prodMk_left s)).mul continuous_const))
    refine hgc.continuousOn.congr fun r hr => ?_
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · have h1 : ∫ s in I01, greenK 1 s * (f : ℝ → ℝ) s = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
          simp [greenK, clamp01_of_mem ⟨zero_le_one, le_rfl⟩,
            clamp01_of_mem ⟨hs.1.le, hs.2.le⟩, max_eq_left hs.2.le]
      simp [y, greenFn, h1]
    · dsimp only [y]; rw [greenFn_eq_integral hfi ⟨hr.1, hlt⟩]
  have hC2_nn : 0 ≤ C2 := by dsimp [C2, C1]; positivity
  exact ⟨y, C2, hlam_ne, hC2_nn, hf_ae_y, hy_eq_ioc, hy_cont, hy_quad⟩

private theorem greenOp_eigvec_is_muRoot {lam : ℝ} {f : L2I} (hf : f ≠ 0)
    (heig : greenOp f = lam • f) :
    ∃ (j : ℕ) (c : ℝ), ∀ᵐ r ∂muI, (f : ℝ → ℝ) r = c * radEig1D (muRoot j) r := by
  obtain ⟨y, C2, hlam_ne, hC2_nn, hf_ae_y, hy_eq_ioc, hy_cont, hy_quad⟩ :=
    greenOp_eigvec_bootstrap hf heig
  have hy_eq : ∀ r ∈ I01, y r = lam⁻¹ * greenFn y r :=
    fun r hr => hy_eq_ioc r ⟨hr.1, hr.2.le⟩
  obtain ⟨hd_fn, hd_der, hbds, _, hg1⟩ := greenFn_c2_of_quad hC2_nn hy_cont hy_quad
  let y' : ℝ → ℝ := fun r => lam⁻¹ * greenDeriv y r
  have hy_d1 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' r) r := fun r hr => by
    have hev : y =ᶠ[nhds r] fun t => lam⁻¹ * greenFn y t := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact hy_eq_ioc t ⟨ht.1, ht.2.le⟩
    exact ((hd_fn r hr).const_mul lam⁻¹).congr_of_eventuallyEq hev
  have hy_d2 : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt y' ((2 / r ^ 2 - lam⁻¹) * y r) r := fun r hr => by
    have h := (hd_der r hr).const_mul lam⁻¹
    refine h.congr_deriv ?_
    have hye := hy_eq_ioc r ⟨hr.1, hr.2.le⟩
    rw [show lam⁻¹ * (2 / r ^ 2 * greenFn y r - y r) = (2 / r ^ 2) * (lam⁻¹ * greenFn y r) -
      lam⁻¹ * y r by ring, ← hy_eq r hr]; ring
  have hy1 : y 1 = 0 := by rw [hy_eq_ioc 1 ⟨zero_lt_one, le_rfl⟩, hg1, mul_zero]
  let C3 : ℝ := 2 * |lam⁻¹| * C2
  have hy_bds : ∀ r ∈ Ioo (0 : ℝ) 1, |y r| ≤ C3 * r ^ 2 ∧ |y' r| ≤ C3 * r := fun r hr => by
    have hb := hbds r hr
    constructor
    · rw [hy_eq_ioc r ⟨hr.1, hr.2.le⟩, abs_mul]
      calc |lam⁻¹| * |greenFn y r| ≤ |lam⁻¹| * (C2 * r ^ 2) :=
            mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)
        _ ≤ C3 * r ^ 2 := by
              dsimp [C3]
              nlinarith [mul_nonneg (abs_nonneg lam⁻¹) hC2_nn, sq_nonneg r]
    · dsimp only [y']; rw [abs_mul]
      calc |lam⁻¹| * |greenDeriv y r| ≤ |lam⁻¹| * (2 * C2 * r) :=
            mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
        _ = C3 * r := by dsimp [C3]; ring
  have hlam_pos : 0 < lam := by
    by_contra hnp
    have hneg : lam < 0 := lt_of_le_of_ne (le_of_not_gt hnp) hlam_ne
    have hli_neg : lam⁻¹ < 0 := inv_lt_zero.mpr hneg
    have hpart : ∀ ε ∈ Ioo (0 : ℝ) 1, (-lam⁻¹) * ∫ r in Ioo ε 1, (y r) ^ 2 ≤ C3 ^ 2 * ε ^ 3 := by
      intro ε hε
      let P : ℝ → ℝ := fun r => y r * y' r
      let P' : ℝ → ℝ := fun r => (y' r) ^ 2 + (2 / r ^ 2 - lam⁻¹) * (y r) ^ 2
      have hPd : ∀ r ∈ Ioo ε 1, HasDerivAt P (P' r) r := fun r hr => by
        have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans hr.1, hr.2⟩
        refine ((hy_d1 r hr').mul (hy_d2 r hr')).congr_deriv ?_
        dsimp only [P']; ring
      have hP1 : Tendsto P (nhdsWithin 1 (Iio 1)) (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (eventually_nhdsWithin_of_forall fun _ _ => norm_nonneg _)
          (eventually_nhdsWithin_of_forall fun r (hr : r < 1) =>
            show ‖P r‖ ≤ if 0 < r then C3 * |y r| else ‖P r‖ by
              by_cases hr0 : 0 < r
              · rw [if_pos hr0, Real.norm_eq_abs, abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  ((hy_bds r ⟨hr0, hr⟩).2.trans (mul_le_of_le_one_right (by dsimp [C3]; positivity)
                    hr.le)) (abs_nonneg _)
              · simp [hr0]) ?_)
        have hev : (fun r : ℝ => if 0 < r then C3 * |y r| else ‖P r‖) =ᶠ[nhdsWithin 1 (Iio 1)]
            fun r => C3 * |y r| := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)] with r (hr : 0 < r)
          simp [hr]
        refine Filter.Tendsto.congr' hev.symm ?_
        have hcy' : Tendsto y (nhdsWithin 1 (Iio 1)) (nhds 0) := by
          rw [← hy1]
          refine (hy_cont 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
          rw [nhdsWithin_le_iff]
          exact mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, mem_Ioi.mpr zero_lt_one,
            fun r ⟨hr1, hr2⟩ => ⟨hr1, le_of_lt hr2⟩⟩
        simpa using hcy'.abs.const_mul C3
      have hP'_c : ContinuousOn P' (Ioo ε 1) := fun r hr => by
        have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans hr.1, hr.2⟩
        exact (((hy_d2 r hr').continuousAt.pow 2).add
          (((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr'.1.ne')).sub
            continuousAt_const).mul ((hy_d1 r hr').continuousAt.pow 2))).continuousWithinAt
      have hP'_int : IntegrableOn P' (Ioo ε 1) volume :=
        (integrableOn_const (C := C3 ^ 2 + (2 / ε ^ 2 - lam⁻¹) * C3 ^ 2)
          (hs := measure_Ioo_lt_top.ne)).mono' (hP'_c.aestronglyMeasurable measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
            have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans hr.1, hr.2⟩
            have hb := hy_bds r hr'
            have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
            have hy1_le : |y r| ≤ C3 := hb.1.trans (mul_le_of_le_one_right hC3
              (pow_le_one₀ hr'.1.le hr'.2.le))
            have hy'1_le : |y' r| ≤ C3 := hb.2.trans (mul_le_of_le_one_right hC3 hr'.2.le)
            have hcoef : 0 ≤ 2 / r ^ 2 - lam⁻¹ := by
              have : 0 ≤ 2 / r ^ 2 := by positivity
              linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P' r from
              add_nonneg (sq_nonneg _) (mul_nonneg hcoef (sq_nonneg _)))]
            refine add_le_add ?_ ?_
            · rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y' r)]) hy'1_le
            · refine mul_le_mul ?_ ?_ (sq_nonneg _)
                (sub_nonneg.mpr (hli_neg.le.trans (by positivity)))
              · linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
                  (sq_pos_of_pos hε.1) (pow_le_pow_left₀ hε.1.le hr.1.le 2)]
              · rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y r)]) hy1_le))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε.2
        hPd ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε.2.le).mpr hP'_int)
        (((hy_d1 ε hε).mul (hy_d2 ε hε)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) hP1
      rw [zero_sub, intervalIntegral.integral_of_le hε.2.le,
        integral_Ioc_eq_integral_Ioo] at hftc
      have hy2_i : IntegrableOn (fun r => (-lam⁻¹) * (y r) ^ 2) (Ioo ε 1) volume :=
        (((hy_cont.mono fun r (hr : r ∈ Ioo ε 1) => ⟨hε.1.trans hr.1, hr.2.le⟩).pow 2).const_mul
          (-lam⁻¹) |> fun hc => (integrableOn_const (C := (-lam⁻¹) * C3 ^ 2)
            (hs := measure_Ioo_lt_top.ne)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
              ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
                have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hε.1.trans hr.1, hr.2⟩
                have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
                have hle : |y r| ≤ C3 := (hy_bds r hr').1.trans
                  (mul_le_of_le_one_right hC3 (pow_le_one₀ hr'.1.le hr'.2.le))
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
                have hysq : (y r) ^ 2 ≤ C3 ^ 2 := by
                  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y r)]) hle
                exact mul_le_mul_of_nonneg_left hysq (by linarith))))
      have hle_int : (-lam⁻¹) * ∫ r in Ioo ε 1, (y r) ^ 2 ≤ ∫ r in Ioo ε 1, P' r := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hy2_i hP'_int measurableSet_Ioo fun r hr => ?_
        dsimp only [P']
        have : 0 ≤ (2 / r ^ 2) * (y r) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        linarith [sq_nonneg (y' r)]
      have hPε : -P ε ≤ C3 ^ 2 * ε ^ 3 := by
        have hb := hy_bds ε hε
        have : |P ε| ≤ C3 ^ 2 * ε ^ 3 := by
          dsimp only [P]; rw [abs_mul]
          calc |y ε| * |y' ε| ≤ (C3 * ε ^ 2) * (C3 * ε) :=
                mul_le_mul hb.1 hb.2 (abs_nonneg _) (by dsimp [C3]; positivity)
            _ = C3 ^ 2 * ε ^ 3 := by ring
        linarith [neg_abs_le (P ε)]
      exact hle_int.trans (hftc.le.trans hPε)
    have hnorm0 : ∀ δ ∈ Ioo (0 : ℝ) 1, ∫ r in Ioo δ 1, (y r) ^ 2 = 0 := fun δ hδ => by
      refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)
      have hle_all : ∀ n : ℕ, (-lam⁻¹) * ∫ r in Ioo δ 1, (y r) ^ 2 ≤
          C3 ^ 2 * (δ / ((n : ℝ) + 2)) ^ 3 := fun n => by
        let ε : ℝ := δ / ((n : ℝ) + 2)
        have hεδ : ε < δ := div_lt_self hδ.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hδ.1 (by positivity), hεδ.trans hδ.2⟩
        have hmono : ∫ r in Ioo δ 1, (y r) ^ 2 ≤ ∫ r in Ioo ε 1, (y r) ^ 2 :=
          setIntegral_mono_set
            ((Lp.memLp f).integrable_sq.congr (by filter_upwards [hf_ae_y] with r hr; rw [hr])
              |>.mono_measure (Measure.restrict_mono
                (show Ioo ε 1 ⊆ Ioo 0 1 from fun r hr => ⟨hε.1.trans hr.1, hr.2⟩) le_rfl))
            (ae_of_all _ fun _ => sq_nonneg _)
            (LE.le.eventuallyLE (show Ioo δ 1 ⊆ Ioo ε 1 from fun r hr => ⟨hεδ.trans hr.1, hr.2⟩))
        exact (mul_le_mul_of_nonneg_left hmono (by linarith)).trans (hpart ε hε)
      have ht0 : Tendsto (fun n : ℕ => C3 ^ 2 * (δ / ((n : ℝ) + 2)) ^ 3) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (nhds 0) :=
          (tendsto_const_nhds (x := δ)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa using (h1.pow 3).const_mul (C3 ^ 2)
      have h0 : (-lam⁻¹) * ∫ r in Ioo δ 1, (y r) ^ 2 ≤ 0 :=
        ge_of_tendsto ht0 (Eventually.of_forall hle_all)
      nlinarith
    have hy0_all : ∀ r ∈ Ioo (0 : ℝ) 1, y r = 0 := fun r hr => by
      by_contra hne
      have hpos : 0 < (y r) ^ 2 := sq_pos_of_pos (abs_pos.mpr hne) |> fun h => by rwa [sq_abs] at h
      have hcy2 : ContinuousAt (fun s => (y s) ^ 2) r := ((hy_d1 r hr).continuousAt).pow 2
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcy2 ((y r) ^ 2 / 2) (half_pos hpos)
      let a : ℝ := max (r / 2) (r - η / 2)
      let b : ℝ := min ((r + 1) / 2) (r + η / 2)
      have hab : a < b := lt_min (max_lt (by linarith [hr.1, hr.2]) (by linarith [hr.2]))
        (max_lt (by linarith [hr.1]) (by linarith))
      have ha0 : 0 < a := lt_max_of_lt_left (half_pos hr.1)
      have hb1 : b < 1 := (min_le_left _ _).trans_lt (by linarith [hr.2])
      have hge : ((y r) ^ 2 / 2) * (b - a) ≤ ∫ s in Ioo a 1, (y s) ^ 2 := by
        have hhi : IntegrableOn (fun s => (y s) ^ 2) (Ioo a 1) volume :=
          ((Lp.memLp f).integrable_sq.congr (by filter_upwards [hf_ae_y] with s hs; rw [hs]))
            |>.mono_measure (Measure.restrict_mono (show Ioo a 1 ⊆ I01 from fun s hs =>
              ⟨ha0.trans hs.1, hs.2⟩) le_rfl)
        calc ((y r) ^ 2 / 2) * (b - a) = ∫ _ in Ioo a b, (y r) ^ 2 / 2 := by
              rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul, mul_comm]
          _ ≤ ∫ s in Ioo a b, (y s) ^ 2 := setIntegral_mono_on
              (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              (hhi.mono_set fun s hs => ⟨hs.1, hs.2.trans hb1⟩)
              measurableSet_Ioo fun s hs => by
                have hd : dist s r < η := by
                  rw [Real.dist_eq, abs_lt]
                  exact ⟨by linarith [(le_max_right (r / 2) (r - η / 2)).trans_lt hs.1],
                    by linarith [hs.2.trans_le (min_le_right ((r + 1) / 2) (r + η / 2))]⟩
                have := hball hd; rw [Real.dist_eq, abs_lt] at this; linarith
          _ ≤ ∫ s in Ioo a 1, (y s) ^ 2 := setIntegral_mono_set hhi
              (ae_of_all _ fun _ => sq_nonneg _)
              (LE.le.eventuallyLE (show Ioo a b ⊆ Ioo a 1 from fun s hs => ⟨hs.1, hs.2.trans hb1⟩))
      rw [hnorm0 a ⟨ha0, hab.trans hb1⟩] at hge
      nlinarith [sub_pos.mpr hab]
    refine hf (Lp.ext_iff.mpr ?_)
    filter_upwards [hf_ae_y, Lp.coeFn_zero ℝ 2 muI, ae_restrict_mem measurableSet_Ioo]
      with r h1 h2 hr
    rw [h1, hy0_all r hr, h2, Pi.zero_apply]
  let μ : ℝ := Real.sqrt (lam⁻¹)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (inv_pos.mpr hlam_pos)
  have hμ_sq : μ ^ 2 = lam⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hlam_pos.le)
  let cy : ℝ := (1 / 3) * lam⁻¹ * ∫ s in Ioo (0 : ℝ) 1, (s⁻¹ - s ^ 2) * y s
  have hy_lim : Tendsto (fun r => y r / r ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds cy) := by
    have hg1_i : IntegrableOn (fun s => (s⁻¹ - s ^ 2) * y s) (Ioo 0 1) volume :=
      (integrableOn_const (C := C2) (hs := measure_Ioo_lt_top.ne)).mono'
        ((((continuousOn_inv₀.mono fun s (hs : s ∈ Ioo 0 1) => hs.1.ne').sub
          (continuous_pow 2).continuousOn).mul (hy_cont.mono Ioo_subset_Ioc_self))
            |>.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
          have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
            sub_nonneg.mpr ((pow_le_one₀ hs.1.le hs.2.le).trans (one_le_inv₀ hs.1 |>.mpr hs.2.le))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          calc (s⁻¹ - s ^ 2) * |y s| ≤ s⁻¹ * (C2 * s ^ 2) :=
                mul_le_mul (by linarith [sq_nonneg s]) (hy_quad s ⟨hs.1, hs.2.le⟩)
                  (abs_nonneg _) (inv_nonneg.mpr hs.1.le)
            _ = C2 * s := by have := hs.1.ne'; field_simp
            _ ≤ C2 := mul_le_of_le_one_right hC2_nn hs.2.le))
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let K : ℝ := |lam⁻¹| * C2 + 1
    refine ⟨min 1 (ε / K), lt_min zero_lt_one (by positivity), fun r (hr0 : 0 < r) hrd => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrd
    have hr1 : r < 1 := hrd.trans_le (min_le_left _ _)
    have hre : r < ε / K := hrd.trans_le (min_le_right _ _)
    have hdiff : y r / r ^ 2 - cy =
        lam⁻¹ * (-(1 / 3) * (∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s) +
          (1 / 3) * ((r⁻¹) ^ 3 - 1) * (∫ s in Ioo 0 r, s ^ 2 * y s)) := by
      rw [hy_eq r ⟨hr0, hr1⟩]
      unfold greenFn cy
      have hsp : ∫ s in Ioo (0 : ℝ) 1, (s⁻¹ - s ^ 2) * y s =
          (∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s) + ∫ s in Ioc r 1, (s⁻¹ - s ^ 2) * y s := by
        have h := (integral_add_compl (s := Iic r) measurableSet_Iic hg1_i).symm
        have hm1 : (volume.restrict (Ioo 0 1)).restrict (Iic r) = volume.restrict (Ioo 0 r) := by
          rw [Measure.restrict_restrict measurableSet_Iic]
          refine Measure.restrict_congr_set ?_
          filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ r by simp [ae_iff]] with s hsr
          exact propext ⟨fun ⟨h1, h2, _⟩ => ⟨h2, lt_of_le_of_ne h1 hsr⟩,
            fun ⟨h1, h2⟩ => ⟨h2.le, h1, h2.trans hr1⟩⟩
        have hm2 : (volume.restrict (Ioo 0 1)).restrict (Iic r)ᶜ = volume.restrict (Ioc r 1) := by
          rw [Measure.restrict_restrict measurableSet_Iic.compl, compl_Iic]
          refine Measure.restrict_congr_set ?_
          filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 1 by simp [ae_iff]] with s hs1
          exact propext ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2.le⟩,
            fun ⟨h1, h2⟩ => ⟨h1, hr0.trans h1, lt_of_le_of_ne h2 hs1⟩⟩
        rwa [hm1, hm2] at h
      rw [hsp]; have := hr0.ne'; field_simp; ring
    rw [Real.dist_eq, hdiff, abs_mul]
    have h1 : |∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s| ≤ C2 * r := by
      calc |∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s|
          ≤ ∫ s in Ioo 0 r, ‖(s⁻¹ - s ^ 2) * y s‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioo 0 r, C2 := setIntegral_mono_on
            (hg1_i.mono_set fun s hs => ⟨hs.1, hs.2.trans hr1⟩).norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs => by
              have hnn : 0 ≤ s⁻¹ - s ^ 2 :=
                sub_nonneg.mpr ((pow_le_one₀ hs.1.le (hs.2.trans hr1).le).trans
                  (one_le_inv₀ hs.1 |>.mpr (hs.2.trans hr1).le))
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
              calc (s⁻¹ - s ^ 2) * |y s| ≤ s⁻¹ * (C2 * s ^ 2) :=
                    mul_le_mul (by linarith [sq_nonneg s])
                      (hy_quad s ⟨hs.1, (hs.2.trans hr1).le⟩) (abs_nonneg _)
                      (inv_nonneg.mpr hs.1.le)
                _ = C2 * s := by have := hs.1.ne'; field_simp
                _ ≤ C2 := mul_le_of_le_one_right hC2_nn (hs.2.trans hr1).le
        _ = C2 * r := by
            rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hr0.le, smul_eq_mul, mul_comm]
    have h2 : |∫ s in Ioo 0 r, s ^ 2 * y s| ≤ C2 * r ^ 5 := by
      have hi2 : IntegrableOn (fun s => s ^ 2 * y s) (Ioo 0 r) volume :=
        (integrableOn_const (C := C2 * r ^ 4) (hs := measure_Ioo_lt_top.ne)).mono'
          (((continuous_pow 2).continuousOn.mul (hy_cont.mono fun s (hs : s ∈ Ioo 0 r) =>
            ⟨hs.1, (hs.2.trans hr1).le⟩)).aestronglyMeasurable measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hs.1)]
            calc s ^ 2 * |y s| ≤ s ^ 2 * (C2 * s ^ 2) :=
                  mul_le_mul_of_nonneg_left (hy_quad s ⟨hs.1, (hs.2.trans hr1).le⟩) (sq_nonneg s)
              _ = C2 * s ^ 4 := by ring
              _ ≤ C2 * r ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 4)
                  hC2_nn))
      calc |∫ s in Ioo 0 r, s ^ 2 * y s|
          ≤ ∫ s in Ioo 0 r, ‖s ^ 2 * y s‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioo 0 r, C2 * r ^ 4 := setIntegral_mono_on hi2.norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hs.1)]
              calc s ^ 2 * |y s| ≤ s ^ 2 * (C2 * s ^ 2) :=
                    mul_le_mul_of_nonneg_left (hy_quad s ⟨hs.1, (hs.2.trans hr1).le⟩) (sq_nonneg s)
                _ = C2 * s ^ 4 := by ring
                _ ≤ C2 * r ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 4)
                    hC2_nn
        _ = C2 * r ^ 5 := by
            rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hr0.le, smul_eq_mul]; ring
    have hr3 : 0 ≤ (r⁻¹) ^ 3 - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (one_le_inv₀ hr0 |>.mpr hr1.le))
    have hmid : |-(1 / 3) * (∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s) +
        (1 / 3) * ((r⁻¹) ^ 3 - 1) * (∫ s in Ioo 0 r, s ^ 2 * y s)| ≤ C2 * r := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
        abs_of_nonneg (mul_nonneg (by norm_num) hr3)]
      have h2' : (1 / 3) * ((r⁻¹) ^ 3 - 1) * |∫ s in Ioo 0 r, s ^ 2 * y s| ≤
          (1 / 3) * C2 * r ^ 2 := by
        calc _ ≤ (1 / 3) * (r⁻¹) ^ 3 * (C2 * r ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by norm_num))
                h2 (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hr0.le) 3))
          _ = (1 / 3) * C2 * r ^ 2 := by have := hr0.ne'; field_simp
      have hr2 : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr0.le hr1.le
      have h1' : (1 / 3 : ℝ) * |∫ s in Ioo 0 r, (s⁻¹ - s ^ 2) * y s| ≤ (1 / 3) * (C2 * r) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h2'' : (1 / 3 : ℝ) * C2 * r ^ 2 ≤ (1 / 3) * (C2 * r) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hC2_nn) (by norm_num)
      calc _ ≤ (1 / 3 : ℝ) * (C2 * r) + (1 / 3) * (C2 * r) := add_le_add h1' (h2'.trans h2'')
        _ = (2 / 3 : ℝ) * (C2 * r) := by ring
        _ ≤ 1 * (C2 * r) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hC2_nn hr0.le)
        _ = C2 * r := one_mul _
    have hK_pos : 0 < K :=
      add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg lam⁻¹) hC2_nn) zero_lt_one
    have h1m := (mul_le_mul_of_nonneg_left hmid (abs_nonneg lam⁻¹)).trans_eq
      (mul_assoc |lam⁻¹| C2 r).symm
    have h2m : (|lam⁻¹| * C2) * r ≤ K * r :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr0.le
    have h3m : K * r < ε := by
      have := (lt_div_iff₀ hK_pos).mp hre; rwa [mul_comm]
    exact (h1m.trans h2m).trans_lt h3m
  let eFn : ℝ → ℝ := radEig1D μ
  obtain ⟨eFn', Ce, hCe_nn, he_d1, he_d2, he_bds, he_lim⟩ := radEig1D_ode_and_bds hμ
  let α : ℝ := cy / (-(1 / 3) * μ ^ 3)
  let z : ℝ → ℝ := fun r => y r - α * eFn r
  let z' : ℝ → ℝ := fun r => y' r - α * eFn' r
  have hz0_all : ∀ r ∈ Ioo (0 : ℝ) 1, z r = 0 := by
    have hC3_nn : 0 ≤ C3 := mul_nonneg (mul_nonneg two_pos.le (abs_nonneg lam⁻¹)) hC2_nn
    refine radial_ode_zero (M := C3 + |α| * Ce) hμ
      (add_nonneg hC3_nn (mul_nonneg (abs_nonneg α) hCe_nn))
      (fun r hr => (hy_d1 r hr).sub ((he_d1 r hr).const_mul α))
      (fun r hr => by
        rw [hμ_sq] at he_d2 ⊢
        refine ((hy_d2 r hr).sub ((he_d2 r hr).const_mul α)).congr_deriv ?_
        change (2 / r ^ 2 - lam⁻¹) * y r - α * ((2 / r ^ 2 - lam⁻¹) * eFn r) =
          (2 / r ^ 2 - lam⁻¹) * (y r - α * eFn r)
        ring)
      (fun r hr => ⟨(abs_sub _ _).trans (by
          rw [abs_mul]
          refine (add_le_add (hy_bds r hr).1
            (mul_le_mul_of_nonneg_left (he_bds r hr).1 (abs_nonneg α))).trans_eq ?_
          ring),
        (abs_sub _ _).trans (by
          rw [abs_mul α (eFn' r)]
          refine (add_le_add (hy_bds r hr).2
            (mul_le_mul_of_nonneg_left (he_bds r hr).2 (abs_nonneg α))).trans_eq ?_
          ring)⟩)
      ?_
    have h := hy_lim.sub (he_lim.const_mul α)
    have h0 : cy - α * (-(1 / 3) * μ ^ 3) = 0 := by
      dsimp only [α]
      rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ.ne')), sub_self]
    rw [h0] at h
    exact h.congr fun r => by dsimp only [z]; ring
  have hy_eq_e : ∀ r ∈ Ioo (0 : ℝ) 1, y r = α * eFn r :=
    fun r hr => sub_eq_zero.mp (hz0_all r hr)
  have hα_ne : α ≠ 0 := fun h0 => hf <| Lp.ext_iff.mpr <| by
    filter_upwards [hf_ae_y, Lp.coeFn_zero ℝ 2 muI, ae_restrict_mem measurableSet_Ioo]
      with r h1 h2 hr
    rw [h1, hy_eq_e r hr, h0, zero_mul, h2, Pi.zero_apply]
  have hD0 : radD μ = 0 := by
    have ht1 : Tendsto y (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      rw [← hy1]
      refine (hy_cont 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, mem_Ioi.mpr zero_lt_one,
        fun r ⟨hr1, hr2⟩ => ⟨hr1, le_of_lt hr2⟩⟩
    have ht2 : Tendsto (fun r => α * eFn r) (nhdsWithin 1 (Iio 1)) (nhds (α * radD μ)) := by
      have hc : ContinuousAt (fun r => α * eFn r) 1 :=
        continuousAt_const.mul (((Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).const_mul μ).continuousAt.sub
            (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).div
              continuousAt_id one_ne_zero))
      have : α * eFn 1 = α * radD μ := by simp [eFn, radEig1D, radD]
      rw [← this]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : y =ᶠ[nhdsWithin 1 (Iio 1)] fun r => α * eFn r :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, mem_Ioi.mpr zero_lt_one, fun r ⟨h1, h2⟩ =>
        hy_eq_e r ⟨h1, h2⟩⟩
    have heq : α * radD μ = 0 := tendsto_nhds_unique (ht2.congr' hev.symm) ht1
    exact (mul_eq_zero.mp heq).resolve_left hα_ne
  obtain ⟨j, hj⟩ := all_pos_roots_radD hμ hD0
  refine ⟨j, α, ?_⟩
  filter_upwards [hf_ae_y, ae_restrict_mem measurableSet_Ioo] with r hr hrm
  rw [hr, hy_eq_e r hrm, ← hj]

private theorem radEig1D_complete_I01 (h : L2I)
    (horth : ∀ j : ℕ, ∫ r in I01, (h : ℝ → ℝ) r * radEig1D (muRoot j) r = 0) : h = 0 := by
  have hmem : h ∈ (⨆ lam : ℝ, Module.End.eigenspace greenOp.toLinearMap lam)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.iSup_induction (fun lam => Module.End.eigenspace greenOp.toLinearMap lam)
      (motive := fun w => @inner ℝ L2I _ w h = 0) hw (fun lam f hf => ?_)
      (inner_zero_left h) (fun a b ha hb => by rw [inner_add_left, ha, hb, add_zero])
    by_cases hf0 : f = 0
    · simp [hf0]
    · obtain ⟨j, c, hae⟩ := greenOp_eigvec_is_muRoot hf0 (Module.End.mem_eigenspace_iff.mp hf)
      rw [L2.inner_def]
      have hc : ∫ r, inner ℝ ((f : ℝ → ℝ) r) ((h : ℝ → ℝ) r) ∂muI =
          ∫ r in I01, c * ((h : ℝ → ℝ) r * radEig1D (muRoot j) r) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with r hr
        change ((h : ℝ → ℝ) r) * ((f : ℝ → ℝ) r) = _
        rw [hr]; ring
      rw [hc, integral_const_mul, horth j, mul_zero]
  rw [greenOp.orthogonalComplement_iSup_eigenspaces_eq_bot greenOp_compact greenOp_symm,
    Submodule.mem_bot] at hmem
  exact hmem

private noncomputable def radSpan : Submodule ℝ L2B :=
  (Submodule.span ℝ (Set.range phiLp)).topologicalClosure

private theorem radial_mem_radSpan {G : ℝ → ℝ} (hGc : Continuous G)
    (hGm : MemLp (fun x : Eucl 5 => G ‖x‖) 2 muB) :
    hGm.toLp (fun x : Eucl 5 => G ‖x‖) ∈ radSpan := by
  let _ : IsFiniteMeasure (volume.restrict I01) := isFiniteMeasure_muI
  let _ : IsFiniteMeasure muI := isFiniteMeasure_muI
  let _ : CompleteSpace radSpan := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have _ : radSpan.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace radSpan
  let gLp : L2B := hGm.toLp (fun x : Eucl 5 => G ‖x‖)
  let p : radSpan := ⟨radSpan.starProjection gLp, Submodule.starProjection_apply_mem radSpan gLp⟩
  let d : L2B := gLp - p.1
  have hd_orth : ∀ j : ℕ, @inner ℝ L2B _ d (phiLp j) = 0 := fun j => by
    have hm : d ∈ radSpanᗮ := Submodule.sub_starProjection_mem_orthogonal gLp
    have hpj : phiLp j ∈ radSpan :=
      (Submodule.span ℝ (Set.range phiLp)).le_topologicalClosure
        (Submodule.subset_span (mem_range_self j))
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal radSpan d).mp hm (phiLp j) hpj
  have hseries_conv : Tendsto (fun n => ∑ j ∈ Finset.range n,
      @inner ℝ L2B _ gLp (phiLp j) • phiLp j) atTop (nhds p.1) := by
    let fR : ℕ → radSpan := fun j =>
      ⟨phiLp j, (Submodule.span ℝ (Set.range phiLp)).le_topologicalClosure
        (Submodule.subset_span (mem_range_self j))⟩
    have hfR_o : Orthonormal ℝ fR := by
      rw [orthonormal_iff_ite]; intro j k
      exact orthonormal_iff_ite.mp phiLp_orthonormal j k
    have hfR_c : ∀ z : radSpan, (∀ j, @inner ℝ radSpan _ z (fR j) = 0) → z = 0 := by
      intro z hz
      have hzo : z.1 ∈ radSpanᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hcl : w ∈ closure (Submodule.span ℝ (Set.range phiLp) : Set L2B) := hw
        have hsp_o : ∀ u ∈ Submodule.span ℝ (Set.range phiLp), @inner ℝ L2B _ u z.1 = 0 :=
          fun u hu => Submodule.span_induction (p := fun u _ => @inner ℝ L2B _ u z.1 = 0)
            (by rintro _ ⟨j, rfl⟩; rw [real_inner_comm]; exact hz j)
            (inner_zero_left _)
            (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hu
        exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
          |>.closure_subset_iff.mpr hsp_o hcl
      have : z.1 ∈ radSpan ⊓ radSpanᗮ := ⟨z.2, hzo⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
      exact Subtype.ext this
    have ht := continuous_subtype_val.continuousAt.tendsto.comp
      (orthonormal_tendsto_of_dense hfR_o hfR_c p)
    refine ht.congr fun n => ?_
    simp only [Function.comp_def, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := hd_orth j; rw [inner_sub_left] at this; exact (sub_eq_zero.mp this).symm
  obtain ⟨CG, hCG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hGc.continuousOn
  have h1D_mem : MemLp (fun r : ℝ => r ^ 2 * G r) 2 muI :=
    MemLp.of_bound (((continuous_pow 2).mul hGc).aestronglyMeasurable) (max CG 0)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hr.1)]
        calc r ^ 2 * |G r| ≤ 1 * max CG 0 := mul_le_mul (pow_le_one₀ hr.1.le hr.2.le)
              (le_trans (show |G r| ≤
                CG by simpa [Real.norm_eq_abs] using hCG r (Ioo_subset_Icc_self hr))
                (le_max_left _ _)) (abs_nonneg _) zero_le_one
          _ = max CG 0 := one_mul _))
  let hLp : L2I := h1D_mem.toLp (fun r => r ^ 2 * G r)
  have he1D_mem : ∀ j : ℕ, MemLp (fun r =>
      (Real.sqrt ((muRoot j) ^ 4 / (2 * (1 + (muRoot j) ^ 2))))⁻¹ *
        radEig1D (muRoot j) r) 2 muI := fun j =>
    let μ := muRoot j
    let cj := Real.sqrt (μ ^ 4 / (2 * (1 + μ ^ 2)))
    MemLp.of_bound
      ((((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
        μ).continuousOn.sub
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
          continuousOn_id fun r (hr : r ∈ I01) => hr.1.ne')
          |>.aestronglyMeasurable measurableSet_Ioo).const_mul cj⁻¹)
      (|cj⁻¹| * (2 * μ))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
        have hμ := muRoot_pos j
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans ?_
        have h1 : |μ * Real.cos (μ * r)| ≤ μ := by
          rw [abs_mul, abs_of_pos hμ]
          exact mul_le_of_le_one_right hμ.le (Real.abs_cos_le_one _)
        have h2 : |Real.sin (μ * r) / r| ≤ μ := by
          rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
          have := Real.abs_sin_le_abs (x := μ * r)
          rwa [abs_of_pos (mul_pos hμ hr.1)] at this
        exact (add_le_add h1 h2).trans_eq (two_mul μ).symm))
  let e1D : ℕ → L2I := fun j => (he1D_mem j).toLp _
  have hrel_coeff : ∀ j : ℕ,
      @inner ℝ L2B _ gLp (phiLp j) = Real.sqrt c5 * @inner ℝ L2I _ hLp (e1D j) := fun j => by
    let μ := muRoot j
    let cj := Real.sqrt (μ ^ 4 / (2 * (1 + μ ^ 2)))
    have hμ := muRoot_pos j
    have hcj_pos : 0 < cj := by dsimp [cj]; positivity
    have hnp_eq : normPsi j = Real.sqrt c5 * cj := by
      unfold normPsi; dsimp only [cj]
      rw [mul_div_assoc, Real.sqrt_mul c5_pos.le]
    rw [show @inner ℝ L2B _ gLp (phiLp j) = ∫ x in ball5, G ‖x‖ * phi j x from
      l2b_inner hGm (phi_mem_H01 j).1]
    let F : ℝ → ℝ := fun r => G r * ((normPsi j)⁻¹ * (-μ ^ 3 * radH (μ ^ 2 * r ^ 2)))
    have hFm : Measurable F :=
      (hGc.mul (continuous_const.mul (continuous_const.mul
        ((contDiff_radHG 0).continuous.comp (continuous_const.mul (continuous_pow
          2)))))).measurable
    change ∫ x in ball5, F ‖x‖ = _
    rw [integral_radial F hFm]
    have hrhs : @inner ℝ L2I _ hLp (e1D j) =
        cj⁻¹ * ∫ r in I01, (r ^ 2 * G r) * radEig1D μ r := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h1D_mem.coeFn_toLp, (he1D_mem j).coeFn_toLp] with r h1 h3
      change ((e1D j : ℝ → ℝ) r) * ((hLp : ℝ → ℝ) r) = _
      rw [show (e1D j : ℝ → ℝ) r = cj⁻¹ * radEig1D μ r from h3,
        show (hLp : ℝ → ℝ) r = r ^ 2 * G r from h1]; ring
    rw [hrhs]
    have hint_c : ∫ r in Ioo (0 : ℝ) 1, F r * r ^ 4 =
        (normPsi j)⁻¹ * ∫ r in I01, (r ^ 2 * G r) * radEig1D μ r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      dsimp only [F]
      rw [radH_sq_eq_radEig1D hμ hr.1]
      have := hr.1.ne'; field_simp; ring
    rw [hint_c, hnp_eq, mul_inv]
    have hrc : Real.sqrt c5 ≠ 0 := (Real.sqrt_pos.mpr c5_pos).ne'
    have hsq : Real.sqrt c5 * Real.sqrt c5 = c5 := Real.mul_self_sqrt c5_pos.le
    calc c5 * ((Real.sqrt c5)⁻¹ * cj⁻¹ * ∫ r in I01, r ^ 2 * G r * radEig1D μ r)
        = ((Real.sqrt c5 * Real.sqrt c5) * (Real.sqrt c5)⁻¹) *
            (cj⁻¹ * ∫ r in I01, r ^ 2 * G r * radEig1D μ r) := by rw [hsq]; ring
      _ = Real.sqrt c5 * (cj⁻¹ * ∫ r in I01, r ^ 2 * G r * radEig1D μ r) := by
          rw [mul_assoc (Real.sqrt c5), mul_inv_cancel₀ hrc, mul_one]
  have he1D_orth : Orthonormal ℝ e1D := by
    rw [orthonormal_iff_ite]; intro j k
    by_cases hjk : j = k
    · subst hjk; simp only [if_true]
      let μ := muRoot j
      let cj := Real.sqrt (μ ^ 4 / (2 * (1 + μ ^ 2)))
      have hμ := muRoot_pos j
      rw [L2.inner_def]
      have hc : ∫ r, inner ℝ ((e1D j : ℝ → ℝ) r) ((e1D j : ℝ → ℝ) r) ∂muI =
          cj⁻¹ ^ 2 * ∫ r in I01, (radEig1D μ r) ^ 2 := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(he1D_mem j).coeFn_toLp] with r hr
        change ((e1D j : ℝ → ℝ) r) * ((e1D j : ℝ → ℝ) r) = _
        rw [show (e1D j : ℝ → ℝ) r = cj⁻¹ * radEig1D μ r from hr]; ring
      rw [hc, I01, radEig1D_L2_sq j, inv_pow]
      dsimp only [cj]
      rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    · simp only [hjk, if_false]
      have h0 := orthonormal_iff_ite.mp phiLp_orthonormal j k
      simp only [hjk, if_false] at h0
      let μj := muRoot j; let μk := muRoot k
      have hμj := muRoot_pos j; have hμk := muRoot_pos k
      let Fjk : ℝ → ℝ := fun r =>
        (-μj ^ 3 * radH (μj ^ 2 * r ^ 2)) * (-μk ^ 3 * radH (μk ^ 2 * r ^ 2))
      have hFm : Measurable Fjk :=
        ((continuous_const.mul ((contDiff_radHG 0).continuous.comp
          (continuous_const.mul (continuous_pow 2)))).mul
          (continuous_const.mul ((contDiff_radHG 0).continuous.comp
            (continuous_const.mul (continuous_pow 2))))).measurable
      rw [phiLp, phiLp, l2b_inner (phi_mem_H01 j).1 (phi_mem_H01 k).1] at h0
      have h1 : ∫ x in ball5, phi j x * phi k x =
          ((normPsi j)⁻¹ * (normPsi k)⁻¹) * ∫ x in ball5, Fjk ‖x‖ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun ball5_meas fun x _ => by simp [phi, psi, Fjk]; ring
      rw [h1, integral_radial Fjk hFm] at h0
      have h2 : ∫ r in Ioo (0 : ℝ) 1, Fjk r * r ^ 4 =
          ∫ r in I01, radEig1D μj r * radEig1D μk r :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr => by
          dsimp only [Fjk]
          rw [radH_sq_eq_radEig1D hμj hr.1, radH_sq_eq_radEig1D hμk hr.1]
          have := hr.1.ne'; field_simp; rfl
      rw [h2] at h0
      have hne : (normPsi j)⁻¹ * (normPsi k)⁻¹ * c5 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (inv_ne_zero (normPsi_pos j).ne')
          (inv_ne_zero (normPsi_pos k).ne')) c5_pos.ne'
      have hint0 : ∫ r in I01, radEig1D μj r * radEig1D μk r = 0 :=
        (mul_eq_zero.mp (by linarith : ((normPsi j)⁻¹ * (normPsi k)⁻¹ * c5) *
          (∫ r in I01, radEig1D μj r * radEig1D μk r) = 0)).resolve_left hne
      let cj := Real.sqrt (μj ^ 4 / (2 * (1 + μj ^ 2)))
      let ck := Real.sqrt (μk ^ 4 / (2 * (1 + μk ^ 2)))
      rw [L2.inner_def]
      have hc : ∫ r, inner ℝ ((e1D j : ℝ → ℝ) r) ((e1D k : ℝ → ℝ) r) ∂muI =
          (cj⁻¹ * ck⁻¹) * ∫ r in I01, radEig1D μj r * radEig1D μk r := by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [(he1D_mem j).coeFn_toLp,
          (he1D_mem k).coeFn_toLp] with r hr1 hr2
        change ((e1D k : ℝ → ℝ) r) * ((e1D j : ℝ → ℝ) r) = _
        rw [show (e1D j : ℝ → ℝ) r = cj⁻¹ * radEig1D μj r from hr1,
          show (e1D k : ℝ → ℝ) r = ck⁻¹ * radEig1D μk r from hr2]; ring
      rw [hc, hint0, mul_zero]
  have he1D_comp : ∀ z : L2I, (∀ j, @inner ℝ L2I _ z (e1D j) = 0) → z = 0 := fun z hz => by
    refine radEig1D_complete_I01 z fun j => ?_
    have hj := hz j
    let μ := muRoot j; have hμ := muRoot_pos j
    let cj := Real.sqrt (μ ^ 4 / (2 * (1 + μ ^ 2)))
    have hcj : cj⁻¹ ≠ 0 := inv_ne_zero (by dsimp [cj]; positivity)
    rw [L2.inner_def] at hj
    have hc : ∫ r, inner ℝ ((z : ℝ → ℝ) r) ((e1D j : ℝ → ℝ) r) ∂muI =
        cj⁻¹ * ∫ r in I01, (z : ℝ → ℝ) r * radEig1D μ r := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [(he1D_mem j).coeFn_toLp] with r hr
      change ((e1D j : ℝ → ℝ) r) * ((z : ℝ → ℝ) r) = _
      rw [show (e1D j : ℝ → ℝ) r = cj⁻¹ * radEig1D μ r from hr]; ring
    rw [hc] at hj
    exact (mul_eq_zero.mp hj).resolve_left hcj
  have hparseval_1D : Tendsto (fun n => ‖∑ j ∈ Finset.range n,
      @inner ℝ L2I _ hLp (e1D j) • e1D j‖ ^ 2) atTop (nhds (‖hLp‖ ^ 2)) :=
    ((orthonormal_tendsto_of_dense he1D_orth he1D_comp hLp).norm).pow 2
  have hnorm_orth : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {b : ℕ → H} (hb : Orthonormal ℝ b) (c : ℕ → ℝ) (n : ℕ),
      ‖∑ j ∈ Finset.range n, c j • b j‖ ^ 2 = ∑ j ∈ Finset.range n, (c j) ^ 2 := by
    intro H _ _ b hb c n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real, ih,
        norm_smul, Real.norm_eq_abs, hb.1 m, mul_one, sq_abs]
      have ho : @inner ℝ H _ (∑ j ∈ Finset.range m, c j • b j) (c m • b m) = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [real_inner_smul_left, real_inner_smul_right,
          hb.2 (Finset.mem_range.mp hj).ne, mul_zero, mul_zero]
      rw [ho]; ring
  have hsum_norm : ∀ n, ‖∑ j ∈ Finset.range n, @inner ℝ L2B _ gLp (phiLp j) • phiLp j‖ ^ 2 =
      c5 * ‖∑ j ∈ Finset.range n, @inner ℝ L2I _ hLp (e1D j) • e1D j‖ ^ 2 := fun n => by
    rw [hnorm_orth (b := phiLp) phiLp_orthonormal (fun j => @inner ℝ L2B _ gLp (phiLp j)) n,
      hnorm_orth (b := e1D) he1D_orth (fun j => @inner ℝ L2I _ hLp (e1D j)) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrel_coeff j, mul_pow, Real.sq_sqrt c5_pos.le]
  have hg_eq_h : ‖gLp‖ ^ 2 = c5 * ‖hLp‖ ^ 2 := by
    rw [show ‖gLp‖ ^ 2 = ∫ x in ball5, (G ‖x‖) ^ 2 from l2b_norm_sq hGm,
      integral_radial (fun r => (G r) ^ 2) (hGc.pow 2).measurable]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [h1D_mem.coeFn_toLp] with r hr
    change ((hLp : ℝ → ℝ) r) * ((hLp : ℝ → ℝ) r) = (G r) ^ 2 * r ^ 4
    rw [show (hLp : ℝ → ℝ) r = r ^ 2 * G r from hr]; ring
  have hp_norm_sq : ‖p.1‖ ^ 2 = ‖gLp‖ ^ 2 := by
    have h1 := (hseries_conv.norm).pow 2
    simp_rw [hsum_norm] at h1
    have h2 := hparseval_1D.const_mul c5
    rw [← hg_eq_h] at h2
    exact tendsto_nhds_unique h1 h2
  have hpyth : ‖gLp‖ ^ 2 = ‖d‖ ^ 2 + ‖p.1‖ ^ 2 := by
    have heq : gLp = d + p.1 := by simp [d]
    have ho : @inner ℝ L2B _ d p.1 = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal radSpan d).mp
        (Submodule.sub_starProjection_mem_orthogonal gLp) p.1 p.2
    conv_lhs => rw [heq]
    rw [norm_add_sq_real, ho]; ring
  have hd0 : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
  have : gLp = p.1 := sub_eq_zero.mp hd0
  change gLp ∈ radSpan; rw [this]; exact p.2

private theorem spectral_block_radial {ν : ℕ → ℝ} {e : ℕ → L2B}
    (hν_anti : Antitone ν) (hν_tend : Tendsto ν atTop (nhds 0))
    (he_eig : ∀ k, dirichletT (e k) = ν k • e k)
    (he_comp : ∀ f : L2B, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ L2B _ f (e k) • e k)
      atTop (nhds f))
    (m : ℕ) :
    ∃ a b : ℕ, m ≤ a ∧ a < b ∧
      ∀ (v : Eucl 5 → ℝ) (hv : MemLp v 2 muB), hv.toLp v ∈ radSpan →
        (fun x => spectralProj ball5 (fun k y => (e k : Eucl 5 → ℝ) y) b v x -
            spectralProj ball5 (fun k y => (e k : Eucl 5 → ℝ) y) a v x) =ᵐ[muB]
          fun x => (∫ y in ball5, v y * phi m y) * phi m x := by
  let νm : ℝ := ((muRoot m) ^ 2)⁻¹
  have hνm_pos : 0 < νm := inv_pos.mpr (sq_pos_of_pos (muRoot_pos m))
  have heig_in : ∀ j : ℕ, ∃ k : ℕ, ν k = ((muRoot j) ^ 2)⁻¹ := fun j => by
    by_contra hno
    have horth : ∀ k, @inner ℝ L2B _ (phiLp j) (e k) = 0 := fun k =>
      dirichletT_symm.orthogonalFamily_eigenspaces (fun h => hno ⟨k, h.symm⟩)
        ⟨phiLp j, Module.End.mem_eigenspace_iff.mpr (phiLp_eig j)⟩
        ⟨e k, Module.End.mem_eigenspace_iff.mpr (he_eig k)⟩
    have ht := he_comp (phiLp j)
    simp_rw [horth, zero_smul, Finset.sum_const_zero] at ht
    have h0 : phiLp j = 0 := tendsto_nhds_unique ht tendsto_const_nhds
    have hn := phiLp_norm j; rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨N0, hN0⟩ := ((tendsto_order.mp hν_tend).2 νm hνm_pos).exists_forall_of_atTop
  have hex_a : ∃ k, ν k ≤ νm := ⟨N0, (hN0 N0 le_rfl).le⟩
  have hex_b : ∃ k, ν k < νm := ⟨N0, hN0 N0 le_rfl⟩
  let a : ℕ := Nat.find hex_a
  let b : ℕ := Nat.find hex_b
  have ha_gt : ∀ k < a, νm < ν k := fun k hk => lt_of_not_ge (Nat.find_min hex_a hk)
  have ha_le : ∀ k, a ≤ k → ν k ≤ νm := fun k hk => (hν_anti hk).trans (Nat.find_spec hex_a)
  have hb_ge : ∀ k < b, νm ≤ ν k := fun k hk => le_of_not_gt (Nat.find_min hex_b hk)
  have hb_lt : ∀ k, b ≤ k → ν k < νm := fun k hk =>
    lt_of_le_of_lt (hν_anti hk) (Nat.find_spec hex_b)
  have hab : a < b := by
    obtain ⟨km, hkm⟩ := heig_in m
    have h1 : a ≤ km := Nat.find_min' hex_a hkm.le
    have h2 : km < b := by
      by_contra hge; exact (hb_lt km (le_of_not_gt hge)).ne hkm
    omega
  have hma : m ≤ a := by
    choose kj hkj using fun j : Fin m => heig_in j.1
    have hlt_a : ∀ j : Fin m, kj j < a := fun j => by
      by_contra hge
      have hle : ν (kj j) ≤ νm := ha_le (kj j) (le_of_not_gt hge)
      rw [hkj j] at hle
      have hgt : νm < ((muRoot j.1) ^ 2)⁻¹ :=
        inv_strictAnti₀ (sq_pos_of_pos (muRoot_pos j.1))
          (pow_lt_pow_left₀ (muRoot_strictMono j.2) (muRoot_pos j.1).le two_ne_zero)
      linarith
    have hinj : Function.Injective kj := fun j1 j2 heq => Fin.ext <| by
      have h1 := hkj j1; rw [heq, hkj j2] at h1
      have hsq : (muRoot j1.1) ^ 2 = (muRoot j2.1) ^ 2 := inv_injective h1.symm
      exact muRoot_strictMono.injective (by nlinarith [muRoot_pos j1.1, muRoot_pos j2.1])
    have hsub : Finset.image kj Finset.univ ⊆ Finset.range a := by
      intro k hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hlt_a j)
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_image_of_injective _ hinj] using hc
  let blk : L2B →L[ℝ] L2B :=
    ∑ k ∈ Finset.Ico a b, (innerSL ℝ (e k)).smulRight (e k)
  have hblk_phi : ∀ j : ℕ, blk (phiLp j) = @inner ℝ L2B _ (phiLp j) (phiLp m) • phiLp m := by
    intro j
    by_cases hjm : j = m
    · subst hjm
      rw [real_inner_self_eq_norm_sq, phiLp_norm j, one_pow, one_smul]
      have hout : ∀ k : ℕ, k ∉ Finset.Ico a b → @inner ℝ L2B _ (phiLp j) (e k) = 0 :=
        fun k hk => by
          have hne : νm ≠ ν k := by
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
            rcases hk with h1 | h2
            · exact (ha_gt k h1).ne
            · exact (hb_lt k h2).ne'
          exact dirichletT_symm.orthogonalFamily_eigenspaces hne
            ⟨phiLp j, Module.End.mem_eigenspace_iff.mpr (phiLp_eig j)⟩
            ⟨e k, Module.End.mem_eigenspace_iff.mpr (he_eig k)⟩
      have hconst : ∀ n ≥ b, (∑ k ∈ Finset.range n, @inner ℝ L2B _ (phiLp j) (e k) • e k) =
          blk (phiLp j) := fun n hn => by
        have hsub : Finset.Ico a b ⊆ Finset.range n := fun k hk =>
          Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hn)
        rw [← Finset.sum_subset hsub (fun k _ hk => by rw [hout k hk, zero_smul])]
        simp [blk, real_inner_comm]
      have ht := (he_comp (phiLp j)).congr' (eventually_atTop.mpr ⟨b, hconst⟩)
      exact (tendsto_nhds_unique ht tendsto_const_nhds).symm
    · rw [phiLp_orthonormal.2 hjm, zero_smul]
      have h0 : ∀ k ∈ Finset.Ico a b, @inner ℝ L2B _ (e k) (phiLp j) = 0 := fun k hk => by
        have hνk : ν k = νm :=
          le_antisymm (ha_le k (Finset.mem_Ico.mp hk).1) (hb_ge k (Finset.mem_Ico.mp hk).2)
        have hne : ν k ≠ ((muRoot j) ^ 2)⁻¹ := by
          rw [hνk]; intro heq
          have hsq := inv_injective heq
          exact hjm (muRoot_strictMono.injective
            (by nlinarith [muRoot_pos m, muRoot_pos j])).symm
        exact dirichletT_symm.orthogonalFamily_eigenspaces hne
          ⟨e k, Module.End.mem_eigenspace_iff.mpr (he_eig k)⟩
          ⟨phiLp j, Module.End.mem_eigenspace_iff.mpr (phiLp_eig j)⟩
      simp only [blk, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact Finset.sum_eq_zero fun k hk => by rw [h0 k hk, zero_smul]
  have hblk_rad : ∀ f ∈ radSpan, blk f = @inner ℝ L2B _ f (phiLp m) • phiLp m := by
    let rhs : L2B →L[ℝ] L2B := (innerSL ℝ (phiLp m)).smulRight (phiLp m)
    have hsp : ∀ f ∈ Submodule.span ℝ (Set.range phiLp), blk f = rhs f := fun f hf =>
      Submodule.span_induction (p := fun f _ => blk f = rhs f)
        (by rintro _ ⟨j, rfl⟩; simp [rhs, hblk_phi j, real_inner_comm])
        (by simp)
        (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
        (fun c x _ hx => by rw [map_smul, map_smul, hx]) hf
    intro f hf
    have heq : blk f = rhs f :=
      (isClosed_eq blk.continuous rhs.continuous).closure_subset_iff.mpr hsp hf
    simpa [rhs, real_inner_comm] using heq
  refine ⟨a, b, hma, hab, fun v hv hvr => ?_⟩
  let w : ℕ → Eucl 5 → ℝ := fun k => (e k : Eucl 5 → ℝ)
  have hblk_v := hblk_rad (hv.toLp v) hvr
  have hcoeff : ∀ k : ℕ, @inner ℝ L2B _ (e k) (hv.toLp v) = ∫ y in ball5, v y * w k y := fun k =>
    by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with y hy
    change ((hv.toLp v : Eucl 5 → ℝ) y) * (w k y) = _; rw [hy]
  have hcm : @inner ℝ L2B _ (hv.toLp v) (phiLp m) = ∫ y in ball5, v y * phi m y :=
    l2b_inner hv (phi_mem_H01 m).1
  have hlhs_ae : ((blk (hv.toLp v) : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
      fun x => spectralProj ball5 w b v x - spectralProj ball5 w a v x := by
    have h1 : blk (hv.toLp v) =
        ∑ k ∈ Finset.Ico a b, (∫ y in ball5, v y * w k y) • e k := by
      simp [blk, hcoeff]
    rw [h1]
    have h2 := Lp.coeFn_finsetSum (Finset.Ico a b)
      (fun k => (∫ y in ball5, v y * w k y) • e k)
    have h3 : ∀ k : Fin b,
        (((∫ y in ball5, v y * w k.1 y) • e k.1 : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
          fun x => (∫ y in ball5, v y * w k.1 y) * w k.1 x := fun k => by
      filter_upwards [Lp.coeFn_smul (∫ y in ball5, v y * w k.1 y) (e k.1)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h2, eventually_all.mpr h3] with x hx hk
    rw [hx, Finset.sum_apply]
    have hs : ∑ k ∈ Finset.Ico a b, (((∫ y in ball5, v y * w k y) • e k : L2B) : Eucl 5 → ℝ) x =
        ∑ k ∈ Finset.Ico a b, (∫ y in ball5, v y * w k y) * w k x :=
      Finset.sum_congr rfl fun k hkm => hk ⟨k, (Finset.mem_Ico.mp hkm).2⟩
    rw [hs, spectralProj, spectralProj, eq_sub_iff_add_eq, add_comm,
      Finset.sum_range_add_sum_Ico _ hab.le]
  have hrhs_ae : ((@inner ℝ L2B _ (hv.toLp v) (phiLp m) • phiLp m : L2B) : Eucl 5 → ℝ) =ᵐ[muB]
      fun x => (∫ y in ball5, v y * phi m y) * phi m x := by
    rw [hcm]
    filter_upwards [Lp.coeFn_smul (∫ y in ball5, v y * phi m y) (phiLp m),
      (phi_mem_H01 m).1.coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, show (phiLp m : Eucl 5 → ℝ) x = phi m x from h2]
  exact hlhs_ae.symm.trans (hblk_v ▸ hrhs_ae)

private theorem one_eighth_pos : (0 : ℝ) < 1 / 8 := by
  norm_num

private theorem one_eighth_lt_quarter : (1 : ℝ) / 8 < 1 / 4 := by
  norm_num

private noncomputable def shellBump : ContDiffBump ((1 : ℝ) / 2) :=
  ⟨1 / 8, 1 / 4, one_eighth_pos, one_eighth_lt_quarter⟩

private noncomputable def shell1D (j : ℕ) (r : ℝ) : ℝ :=
  shellBump r * Real.cos (muRoot j * r)

private noncomputable def shell (j : ℕ) (x : Eucl 5) : ℝ :=
  shell1D j ‖x‖

private theorem shellBump_zero_outside {r : ℝ} (hr : r ≤ 1 / 4 ∨ 3 / 4 ≤ r) :
    shellBump r = 0 :=
  shellBump.zero_of_le_dist <| by
    change (1 : ℝ) / 4 ≤ dist r (1 / 2)
    rw [Real.dist_eq, le_abs]
    rcases hr with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private theorem shell1D_smooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (shell1D j) :=
  (shellBump.contDiff (n := (⊤ : ℕ∞))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private theorem hasFDerivAt_norm_eucl5 {x : Eucl 5} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Eucl 5 => ‖y‖)
      (∑ i : Fin 5, (x i / ‖x‖) • (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : (fun y : Eucl 5 => ‖y‖) = fun y : Eucl 5 => Real.sqrt (∑ i : Fin 5, y i ^ 2) :=
    funext fun y => by rw [← norm_sq_eucl, Real.sqrt_sq (norm_nonneg y)]
  rw [heq]
  have hs := (Real.hasDerivAt_sqrt (by rw [← norm_sq_eucl]; exact (sq_pos_of_pos
    hnx).ne')).comp_hasFDerivAt
    x (hasFDerivAt_norm_sq_eucl x)
  have hrt : Real.sqrt (∑ i : Fin 5, x i ^ 2) = ‖x‖ := by
    rw [← norm_sq_eucl, Real.sqrt_sq (norm_nonneg x)]
  refine hs.congr_fderiv ?_
  ext v
  simp only [hrt, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by field_simp

private theorem radial_pd_and_lap {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    {x : Eucl 5} (hx : x ≠ 0) :
    (∀ i : Fin 5, partialDeriv i (fun y : Eucl 5 => F ‖y‖) x =
      deriv F ‖x‖ * (x i / ‖x‖)) ∧
    (∑ i : Fin 5, partialDeriv i (partialDeriv i (fun y : Eucl 5 => F ‖y‖)) x) =
      deriv (deriv F) ‖x‖ + (4 / ‖x‖) * deriv F ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpd : ∀ (i : Fin 5) {y : Eucl 5}, y ≠ 0 →
      partialDeriv i (fun z : Eucl 5 => F ‖z‖) y = deriv F ‖y‖ * (y i / ‖y‖) := fun i {y} hy => by
    have hd := ((hF.differentiable (by simp) ‖y‖).hasDerivAt).comp_hasFDerivAt y
      (hasFDerivAt_norm_eucl5 hy)
    change HasFDerivAt (fun z : Eucl 5 => F ‖z‖) _ y at hd
    rw [partialDeriv, hd.fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    congr 1
    change ∑ j : Fin 5, y j / ‖y‖ * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = y i / ‖y‖
    simp [EuclideanSpace.single, PiLp.single_apply]
  refine ⟨fun i => hpd i hx, ?_⟩
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := contDiff_deriv_of_top hF
  have hpd2 : ∀ i : Fin 5, partialDeriv i (partialDeriv i (fun y : Eucl 5 => F ‖y‖)) x =
      deriv (deriv F) ‖x‖ * (x i ^ 2 / ‖x‖ ^ 2) +
        deriv F ‖x‖ * (1 / ‖x‖ - x i ^ 2 / ‖x‖ ^ 3) := fun i => by
    have hev : partialDeriv i (fun y : Eucl 5 => F ‖y‖) =ᶠ[nhds x]
        fun y : Eucl 5 => deriv F ‖y‖ * (y i / ‖y‖) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact hpd i hy
    have ha := ((hF1.differentiable (by simp) ‖x‖).hasDerivAt).comp_hasFDerivAt x
      (hasFDerivAt_norm_eucl5 hx)
    have hbi : HasFDerivAt (fun y : Eucl 5 => y i) (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ).hasFDerivAt
    let dn : Eucl 5 →L[ℝ] ℝ :=
      ∑ j : Fin 5, (x j / ‖x‖) • (EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)
    have hni : HasFDerivAt (fun y : Eucl 5 => (‖y‖)⁻¹) ((-(‖x‖ ^ 2)⁻¹) • dn) x :=
      (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x (hasFDerivAt_norm_eucl5 hx)
    have hb : HasFDerivAt (fun y : Eucl 5 => y i / ‖y‖)
        ((‖x‖)⁻¹ • (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ) +
          (x i) • ((-(‖x‖ ^ 2)⁻¹) • dn)) x := by
      have hm := hbi.mul hni
      change HasFDerivAt (fun y : Eucl 5 => y i * (‖y‖)⁻¹) _ x at hm ⊢
      refine hm.congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hab : HasFDerivAt (fun y : Eucl 5 => deriv F ‖y‖ * (y i / ‖y‖)) _ x := ha.mul hb
    rw [partialDeriv, hev.fderiv_eq, hab.fderiv]
    simp only [dn, add_apply, smul_apply, sum_apply, smul_eq_mul]
    have hsi : ∑ j : Fin 5, x j / ‖x‖ * ((EuclideanSpace.proj j : Eucl 5 →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)) = x i / ‖x‖ := by
      change ∑ j : Fin 5, x j / ‖x‖ * (EuclideanSpace.single i (1 : ℝ) : Eucl 5) j = x i / ‖x‖
      simp [EuclideanSpace.single, PiLp.single_apply]
    have hpi : (EuclideanSpace.proj i : Eucl 5 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ) : Eucl 5) i = 1
      simp [EuclideanSpace.single]
    rw [hsi, hpi]
    dsimp only [Function.comp_apply]
    have := hnx.ne'; field_simp; ring
  simp_rw [hpd2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← norm_sq_eucl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have := hnx.ne'; field_simp; ring

private theorem shell_isTest (j : ℕ) : IsTestFunction ball5 (shell j) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (shell j) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 1 / 4
    · have hev : shell j =ᶠ[nhds x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hx : x ∈ Metric.ball 0 (1 /
          4))]
          with y hy
        have hny : ‖y‖ < 1 / 4 := by simpa using hy
        simp [shell, shell1D, shellBump_zero_outside (Or.inl hny.le)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxp : 0 < ‖x‖ := by linarith
      have hnorm_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Eucl 5 => ‖y‖) x := by
        have heq : (fun y : Eucl 5 => ‖y‖) = fun y : Eucl 5 => Real.sqrt (‖y‖ ^ 2) :=
          funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
        rw [heq]
        exact (Real.contDiffAt_sqrt (sq_pos_of_pos hxp).ne').comp x
          contDiff_norm_sq_eucl5.contDiffAt
      exact (shell1D_smooth j).contDiffAt.comp x hnorm_sm
  have hts : tsupport (shell j) ⊆ Metric.closedBall 0 (3 / 4) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hx (by simp [shell, shell1D, shellBump_zero_outside (Or.inr (lt_of_not_ge hgt).le)])
  exact ⟨hsm, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans hts),
    hts.trans (Metric.closedBall_subset_ball (by norm_num))⟩

private theorem shell_abs_le_one (j : ℕ) (x : Eucl 5) : |shell j x| ≤ 1 := by
  unfold shell shell1D
  rw [abs_mul, abs_of_nonneg shellBump.nonneg]
  exact mul_le_one₀ shellBump.le_one (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem shell_mem_radSpan (j : ℕ) :
    (test_memLp (shell_isTest j) 2).toLp (shell j) ∈ radSpan :=
  radial_mem_radSpan (shell1D_smooth j).continuous (test_memLp (shell_isTest j) 2)

private theorem shell_bounds :
    ∃ (Cgrad Coff : ℝ), 0 < Cgrad ∧ 0 < Coff ∧
      (∀ (j : ℕ) (i : Fin 5) (x : Eucl 5), |partialDeriv i (shell j) x| ≤ Cgrad * muRoot j) ∧
      (∀ (j m : ℕ), |∫ x in ball5, shell j x * phi m x| ≤
        Coff * (muRoot j) ^ 2 / (muRoot m) ^ 2) := by
  have hb1 : ContDiff ℝ (⊤ : ℕ∞) (deriv shellBump) :=
    contDiff_deriv_of_top (shellBump.contDiff (n := (⊤ : ℕ∞)))
  have hb2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv shellBump)) := contDiff_deriv_of_top hb1
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hb1.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hb2.continuous.continuousOn
  let B1 : ℝ := max M1 0
  let B2 : ℝ := max M2 0
  have hB1 : ∀ r : ℝ, |deriv shellBump r| ≤ B1 := fun r => by
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · refine le_trans ?_ (le_max_left _ _); have := hM1 r hr; rwa [Real.norm_eq_abs] at this
    · rw [mem_Icc, not_and_or, not_le, not_le] at hr
      have hev : (shellBump : ℝ → ℝ) =ᶠ[nhds r] 0 := by
        rcases hr with h | h
        · filter_upwards [isOpen_Iio.mem_nhds (h.trans (by norm_num : (0 : ℝ) < 1 / 4))]
            with s (hs : s < 1 / 4); exact shellBump_zero_outside (Or.inl hs.le)
        · filter_upwards [isOpen_Ioi.mem_nhds (lt_trans (by norm_num : (3 : ℝ) / 4 < 1) h)]
            with s (hs : 3 / 4 < s); exact shellBump_zero_outside (Or.inr hs.le)
      rw [hev.deriv_eq]; simp; exact le_max_right _ _
  have hB2 : ∀ r : ℝ, |deriv (deriv shellBump) r| ≤ B2 := fun r => by
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · refine le_trans ?_ (le_max_left _ _); have := hM2 r hr; rwa [Real.norm_eq_abs] at this
    · rw [mem_Icc, not_and_or, not_le, not_le] at hr
      have hev : deriv (shellBump : ℝ → ℝ) =ᶠ[nhds r] 0 := by
        rcases hr with h | h
        · filter_upwards [isOpen_Iio.mem_nhds (h.trans (by norm_num : (0 : ℝ) < 1 / 4))]
            with s (hs : s < 1 / 4)
          have h2 : (shellBump : ℝ → ℝ) =ᶠ[nhds s] 0 := by
            filter_upwards [isOpen_Iio.mem_nhds hs] with t (ht : t < 1 / 4)
            exact shellBump_zero_outside (Or.inl ht.le)
          simp [h2.deriv_eq]
        · filter_upwards [isOpen_Ioi.mem_nhds (lt_trans (by norm_num : (3 : ℝ) / 4 < 1) h)]
            with s (hs : 3 / 4 < s)
          have h2 : (shellBump : ℝ → ℝ) =ᶠ[nhds s] 0 := by
            filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 3 / 4 < t)
            exact shellBump_zero_outside (Or.inr ht.le)
          simp [h2.deriv_eq]
      rw [hev.deriv_eq]; simp; exact le_max_right _ _
  have hd1_eq : ∀ j r, deriv (shell1D j) r =
      deriv shellBump r * Real.cos (muRoot j * r) -
        shellBump r * (muRoot j * Real.sin (muRoot j * r)) := fun j r => by
    have ha := ((shellBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) r).hasDerivAt
    have hb := (Real.hasDerivAt_cos (muRoot j * r)).comp r ((hasDerivAt_id r).const_mul (muRoot j))
    have hab : HasDerivAt (shell1D j) _ r := ha.mul hb
    rw [hab.deriv]; ring
  have hd2_eq : ∀ j r, deriv (deriv (shell1D j)) r =
      deriv (deriv shellBump) r * Real.cos (muRoot j * r) -
        2 * deriv shellBump r * (muRoot j * Real.sin (muRoot j * r)) -
        shellBump r * ((muRoot j) ^ 2 * Real.cos (muRoot j * r)) := fun j r => by
    have hfn : deriv (shell1D j) = _ := funext (hd1_eq j)
    rw [hfn]
    have ha1 := (hb1.differentiable (by simp) r).hasDerivAt
    have hb1' := (Real.hasDerivAt_cos (muRoot j * r)).comp r
      ((hasDerivAt_id r).const_mul (muRoot j))
    have ha2 := ((shellBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) r).hasDerivAt
    have hb2' := ((Real.hasDerivAt_sin (muRoot j * r)).comp r
      ((hasDerivAt_id r).const_mul (muRoot j))).const_mul (muRoot j)
    have ha2' : HasDerivAt shellBump (deriv shellBump r) r :=
      ((shellBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) r).hasDerivAt
    have _ := ha2
    have h2s : HasDerivAt (fun s => muRoot j * Real.sin (muRoot j * s))
        (muRoot j * (Real.cos (muRoot j * r) * (muRoot j * 1))) r :=
      ((Real.hasDerivAt_sin (muRoot j * r)).comp r
        ((hasDerivAt_id r).const_mul (muRoot j))).const_mul (muRoot j)
    have h2p : HasDerivAt (fun s => shellBump s * (muRoot j * Real.sin (muRoot j * s))) _ r :=
      ha2'.mul h2s
    have h1p : HasDerivAt (fun s => deriv shellBump s * Real.cos (muRoot j * s)) _ r :=
      ha1.mul hb1'
    have htot : HasDerivAt (fun s => deriv shellBump s * Real.cos (muRoot j * s) -
        shellBump s * (muRoot j * Real.sin (muRoot j * s))) _ r := h1p.sub h2p
    exact htot.deriv.trans (by ring)
  let Cgrad : ℝ := B1 + 1
  have hd1_bd : ∀ j r, |deriv (shell1D j) r| ≤ Cgrad * muRoot j := fun j r => by
    have hμ1 : 1 ≤ muRoot j := (lt_trans (by norm_num : (1 : ℝ) < 3) (muRoot_gt_three j)).le
    have hμ0 : 0 ≤ muRoot j := (muRoot_pos j).le
    rw [hd1_eq]
    refine (abs_sub _ _).trans ?_
    have h1 : |deriv shellBump r * Real.cos (muRoot j * r)| ≤ B1 * muRoot j := by
      rw [abs_mul]
      calc |deriv shellBump r| * |Real.cos (muRoot j * r)| ≤ B1 * 1 :=
            mul_le_mul (hB1 r) (Real.abs_cos_le_one _) (abs_nonneg _) (le_max_right _ _)
        _ ≤ B1 * muRoot j := mul_le_mul_of_nonneg_left hμ1 (le_max_right _ _)
    have h2 : |shellBump r * (muRoot j * Real.sin (muRoot j * r))| ≤ muRoot j := by
      rw [abs_mul, abs_mul, abs_of_nonneg shellBump.nonneg, abs_of_nonneg hμ0]
      calc shellBump r * (muRoot j * |Real.sin (muRoot j * r)|)
          ≤ 1 * (muRoot j * 1) := mul_le_mul shellBump.le_one
            (by simpa only [mul_one] using mul_le_of_le_one_right hμ0 (Real.abs_sin_le_one _)) (by
              positivity) zero_le_one
        _ = muRoot j := by ring
    dsimp [Cgrad]; linarith
  let Clap : ℝ := B2 + 2 * B1 + 1 + 16 * Cgrad
  have hlap_bd : ∀ (j : ℕ) (x : Eucl 5),
      |∑ i : Fin 5, partialDeriv i (partialDeriv i (shell j)) x| ≤ Clap * (muRoot j) ^ 2 := by
    intro j x
    by_cases hx : ‖x‖ < 1 / 4
    · have hev : shell j =ᶠ[nhds x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hx : x ∈ Metric.ball 0 (1 /
          4))]
          with y hy
        simp [shell, shell1D, shellBump_zero_outside (Or.inl (by simpa using hy : ‖y‖ < 1 / 4).le)]
      have h0 : ∀ i : Fin 5, partialDeriv i (partialDeriv i (shell j)) x = 0 := fun i => by
        have hev1 : partialDeriv i (shell j) =ᶠ[nhds x] 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (by simpa using hx : x ∈ Metric.ball 0 (1 / 4))] with y hy
          have h2 : shell j =ᶠ[nhds y] 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
            simp [shell, shell1D, shellBump_zero_outside
              (Or.inl (by simpa using hz : ‖z‖ < 1 / 4).le)]
          simp [partialDeriv, h2.fderiv_eq]
        simp [partialDeriv, hev1.fderiv_eq]
      simp_rw [h0]; simp only [Finset.sum_const_zero, abs_zero]
      exact mul_nonneg (by dsimp [Clap, Cgrad, B1, B2]; positivity) (sq_nonneg _)
    · have hr : (1 : ℝ) / 4 ≤ ‖x‖ := le_of_not_gt hx
      have hxne : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hsh_eq : shell j = fun y : Eucl 5 => shell1D j ‖y‖ := rfl
      rw [hsh_eq, (radial_pd_and_lap (shell1D_smooth j) hxne).2]
      refine (abs_add_le _ _).trans ?_
      have hμ : 1 ≤ muRoot j := (lt_trans (by norm_num : (1 : ℝ) < 3) (muRoot_gt_three j)).le
      have hμ2 : muRoot j ≤ (muRoot j) ^ 2 := by nlinarith
      have h1_sq : 1 ≤ (muRoot j) ^ 2 := by nlinarith
      have ht1 : |deriv (deriv (shell1D j)) ‖x‖| ≤ (B2 + 2 * B1 + 1) * (muRoot j) ^ 2 := by
        rw [hd2_eq]
        refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
        have ha : |deriv (deriv shellBump) ‖x‖ * Real.cos (muRoot j * ‖x‖)| ≤
            B2 * (muRoot j) ^ 2 := by
          rw [abs_mul]
          calc _ ≤ B2 * 1 := mul_le_mul (hB2 _) (Real.abs_cos_le_one _)
                (abs_nonneg _) (le_max_right _ _)
            _ ≤ B2 * (muRoot j) ^ 2 := mul_le_mul_of_nonneg_left h1_sq (le_max_right _ _)
        have hb : |2 * deriv shellBump ‖x‖ * (muRoot j * Real.sin (muRoot j * ‖x‖))| ≤
            2 * B1 * (muRoot j) ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (muRoot_pos j)]
          have : |deriv shellBump ‖x‖| * (muRoot j * |Real.sin (muRoot j * ‖x‖)|) ≤
              B1 * muRoot j :=
            mul_le_mul (hB1 _) (mul_le_of_le_one_right (muRoot_pos j).le (Real.abs_sin_le_one _))
              (by positivity) (le_max_right _ _)
          nlinarith [le_max_right M1 0]
        have hc : |shellBump ‖x‖ * ((muRoot j) ^ 2 * Real.cos (muRoot j * ‖x‖))| ≤
            (muRoot j) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg shellBump.nonneg, abs_of_nonneg (sq_nonneg _)]
          calc shellBump ‖x‖ * ((muRoot j) ^ 2 * |Real.cos (muRoot j * ‖x‖)|) ≤ 1 *
                ((muRoot j) ^ 2 * 1) := mul_le_mul shellBump.le_one
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _))
                (by positivity) zero_le_one
            _ = (muRoot j) ^ 2 := by ring
        linarith
      have ht2 : |(4 / ‖x‖) * deriv (shell1D j) ‖x‖| ≤ 16 * Cgrad * (muRoot j) ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / ‖x‖)]
        have h4 : 4 / ‖x‖ ≤ 16 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hC : 0 ≤ Cgrad := by dsimp [Cgrad, B1]; positivity
        calc (4 / ‖x‖) * |deriv (shell1D j) ‖x‖| ≤ 16 * (Cgrad * muRoot j) :=
              mul_le_mul h4 (hd1_bd j ‖x‖) (abs_nonneg _) (by norm_num)
          _ ≤ 16 * Cgrad * (muRoot j) ^ 2 := by nlinarith
      dsimp only [Clap]; linarith
  let Coff : ℝ := Clap * Real.sqrt volB
  refine ⟨Cgrad, Coff, by dsimp [Cgrad, B1]; positivity,
    by dsimp [Coff, Clap, Cgrad, B1, B2]; have := volB_pos; positivity,
    fun j i x => ?_, fun j m => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      have hev : shell j =ᶠ[nhds (0 : Eucl 5)] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with y hy
        simp [shell, shell1D, shellBump_zero_outside (Or.inl (by simpa using hy : ‖y‖ < 1 / 4).le)]
      rw [partialDeriv, hev.fderiv_eq]; simp
      have hCg : 0 ≤ Cgrad := add_nonneg (le_max_right _ _) zero_le_one
      exact mul_nonneg hCg (muRoot_pos j).le
    · have hsh_eq : shell j = fun y : Eucl 5 => shell1D j ‖y‖ := rfl
      rw [hsh_eq, (radial_pd_and_lap (shell1D_smooth j) hx).1 i, abs_mul, abs_div,
        abs_of_pos (norm_pos_iff.mpr hx)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one (norm_pos_iff.mpr hx)).mpr (norm_coord_le_eucl5 x i))
        |>.trans (hd1_bd j ‖x‖)
  · have hpm := phi_mem_H01 m
    have hsh := shell_isTest j
    have hibp1 : (muRoot m) ^ 2 * ∫ x in ball5, phi m x * shell j x =
        ∑ i : Fin 5, ∫ x in ball5,
          ((normPsi m)⁻¹ * partialDeriv i (psi (muRoot m)) x) * partialDeriv i (shell j) x := by
      have hw := psi_weak_test (muRoot m) hsh
      have hl : (∑ i : Fin 5, ∫ x in ball5,
          ((normPsi m)⁻¹ * partialDeriv i (psi (muRoot m)) x) * partialDeriv i (shell j) x) =
          (normPsi m)⁻¹ * ∑ i : Fin 5,
            ∫ x in ball5, partialDeriv i (psi (muRoot m)) x * partialDeriv i (shell j) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_assoc]; exact integral_const_mul _ _
      rw [hl, hw]; unfold phi; simp_rw [mul_assoc, integral_const_mul]; ring
    have hibp2 : ∀ i : Fin 5, ∫ x in ball5,
        ((normPsi m)⁻¹ * partialDeriv i (psi (muRoot m)) x) * partialDeriv i (shell j) x =
        - ∫ x in ball5, phi m x * partialDeriv i (partialDeriv i (shell j)) x := fun i => by
      have := hpm.2.2.1 i (partialDeriv i (shell j)) (test_hasCompactSupport_partialDeriv i hsh)
      linarith
    simp_rw [hibp2] at hibp1
    let lapSh : Eucl 5 → ℝ := fun x => ∑ i : Fin 5, partialDeriv i (partialDeriv i (shell j)) x
    have hlap_m : MemLp lapSh 2 muB :=
      memLp_finsetSum Finset.univ fun i _ =>
        test_memLp (test_hasCompactSupport_partialDeriv i
          (test_hasCompactSupport_partialDeriv i hsh)) 2
    have hsum_eq : (∑ i : Fin 5, - ∫ x in ball5,
        phi m x * partialDeriv i (partialDeriv i (shell j)) x) =
        - ∫ x in ball5, phi m x * lapSh x := by
      rw [Finset.sum_neg_distrib, neg_inj]
      have hi : ∀ i ∈ (Finset.univ : Finset (Fin 5)), IntegrableOn
          (fun x => phi m x * partialDeriv i (partialDeriv i (shell j)) x) ball5 volume :=
        fun i _ => hpm.1.integrable_mul (test_memLp (test_hasCompactSupport_partialDeriv i
          (test_hasCompactSupport_partialDeriv i hsh)) 2)
      rw [← integral_finsetSum _ hi]
      exact setIntegral_congr_fun ball5_meas fun x _ => by simp [lapSh, Finset.mul_sum]
    rw [hsum_eq] at hibp1
    have hlap_norm : ‖hlap_m.toLp lapSh‖ ≤ Coff * (muRoot j) ^ 2 := by
      have hsq : ‖hlap_m.toLp lapSh‖ ^ 2 ≤ (Coff * (muRoot j) ^ 2) ^ 2 := by
        rw [l2b_norm_sq hlap_m]
        calc ∫ x in ball5, (lapSh x) ^ 2
            ≤ ∫ _ in ball5, (Clap * (muRoot j) ^ 2) ^ 2 :=
              setIntegral_mono_on hlap_m.integrable_sq
                (integrableOn_const (hs := volume_ball5_lt_top.ne)) ball5_meas fun x _ => by
                  have hcl0 : 0 ≤ Clap * muRoot j ^ 2 := by positivity
                  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (lapSh x)]) (hlap_bd j x)
          _ = (Coff * (muRoot j) ^ 2) ^ 2 := by
              rw [setIntegral_const, measureReal_def, smul_eq_mul]
              dsimp only [Coff, volB]
              have hsqv : (Real.sqrt (volume ball5).toReal) ^ 2 = (volume ball5).toReal :=
                Real.sq_sqrt ENNReal.toReal_nonneg
              linear_combination -(Clap ^ 2 * (muRoot j ^ 2) ^ 2) * hsqv
      exact le_of_sq_le_sq hsq (by
        have : 0 < Coff := by dsimp [Coff, Clap, Cgrad, B1, B2]; have := volB_pos; positivity
        positivity)
    have hcs : |∫ x in ball5, phi m x * lapSh x| ≤ Coff * (muRoot j) ^ 2 := by
      rw [← l2b_inner hpm.1 hlap_m]
      calc |@inner ℝ L2B _ (phiLp m) (hlap_m.toLp lapSh)|
          ≤ ‖phiLp m‖ * ‖hlap_m.toLp lapSh‖ := abs_real_inner_le_norm _ _
        _ = ‖hlap_m.toLp lapSh‖ := by rw [phiLp_norm m, one_mul]
        _ ≤ Coff * (muRoot j) ^ 2 := hlap_norm
    have hcomm : ∫ x in ball5, shell j x * phi m x = ∫ x in ball5, phi m x * shell j x :=
      setIntegral_congr_fun ball5_meas fun x _ => mul_comm _ _
    rw [hcomm, le_div_iff₀ (sq_pos_of_pos (muRoot_pos m)), mul_comm _ ((muRoot m) ^ 2),
      ← abs_of_pos (sq_pos_of_pos (muRoot_pos m)), ← abs_mul, hibp1, abs_neg]
    exact hcs

private theorem shell_diag_lower :
    ∃ (J0 : ℕ) (c0 : ℝ), 0 < c0 ∧ ∀ j ≥ J0, c0 ≤ ∫ x in ball5, shell j x * phi j x := by
  let g : ℝ → ℝ := fun r => shellBump r * r ^ 2
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g :=
    (shellBump.contDiff (n := (⊤ : ℕ∞))).mul (contDiff_id.pow 2)
  have hg_d1 : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_deriv_of_top hg_sm
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hg_d1.continuous.continuousOn
  let Bg : ℝ := max Mg 0
  have hmain_ge : (1 : ℝ) / 64 ≤ (1 / 2) * ∫ r in Ioo (0 : ℝ) 1, g r := by
    have hsub : Ioc ((3 : ℝ) / 8) (5 / 8) ⊆ Ioo (0 : ℝ) 1 :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hge : ∫ r in Ioc ((3 : ℝ) / 8) (5 / 8), ((3 : ℝ) / 8) ^ 2 ≤
        ∫ r in Ioo (0 : ℝ) 1, g r := by
      refine le_trans (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hg_sm.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          (show Ioc ((3 : ℝ) / 8) (5 / 8) ⊆ Icc 0 1 from fun r hr => ⟨by linarith [hr.1],
            by linarith [hr.2]⟩))
        measurableSet_Ioc fun r hr => ?_)
        (setIntegral_mono_set
          ((hg_sm.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioo_subset_Icc_self)
          (ae_of_all _ fun r => mul_nonneg shellBump.nonneg (sq_nonneg r)) hsub.eventuallyLE)
      dsimp only [g]
      have hb1 : shellBump r = 1 := shellBump.one_of_mem_closedBall (by
        simp only [shellBump, Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      rw [hb1, one_mul]; exact pow_le_pow_left₀ (by norm_num) hr.1.le 2
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hge
    linarith
  obtain ⟨J0, hJ0⟩ := exists_nat_gt ((Bg + 2) * 128 / Real.pi)
  let c0 : ℝ := Real.sqrt (2 * c5) / 128
  refine ⟨J0, c0, by dsimp [c0]; have := c5_pos; positivity, fun j hj => ?_⟩
  let μ : ℝ := muRoot j
  have hμ : 0 < μ := muRoot_pos j
  have hμ_big : (Bg + 2) * 128 < μ := by
    have h1 := (muRoot_mem j).1
    have h2 := (div_lt_iff₀ Real.pi_pos).mp hJ0
    have hle : (J0 : ℝ) ≤ j := Nat.cast_le.mpr hj
    nlinarith [Real.pi_pos]
  let F : ℝ → ℝ := fun r => shell1D j r * ((normPsi j)⁻¹ * (-μ ^ 3 * radH (μ ^ 2 * r ^ 2)))
  have hFm : Measurable F := ((shell1D_smooth j).continuous.mul (continuous_const.mul
    (continuous_const.mul ((contDiff_radHG 0).continuous.comp
      (continuous_const.mul (continuous_pow 2)))))).measurable
  change c0 ≤ ∫ x in ball5, F ‖x‖
  rw [integral_radial F hFm]
  have hrew : ∫ r in Ioo (0 : ℝ) 1, F r * r ^ 4 =
      ((normPsi j)⁻¹ * μ) *
        ((1 / 2) * (∫ r in Ioo (0 : ℝ) 1, g r) +
          (1 / 2) * (∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r)) -
          (1 / (2 * μ)) * (∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r))) := by
    have h1 : IntegrableOn (fun r => (1 / 2) * g r) (Ioo 0 1) volume :=
      (((hg_sm.continuous.const_mul _).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
    have h2 : IntegrableOn (fun r => (1 / 2) * (g r * Real.cos (2 * μ * r))) (Ioo 0 1) volume :=
      ((((hg_sm.continuous.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).const_mul _).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self)
    have h3 : IntegrableOn (fun r => (1 / (2 * μ)) * (shellBump r * r * Real.sin (2 * μ * r)))
        (Ioo 0 1) volume :=
      ((((((shellBump.contDiff (n := (⊤ : ℕ∞))).continuous.mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul
          _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    have hcongr : ∫ r in Ioo (0 : ℝ) 1, F r * r ^ 4 =
        ((normPsi j)⁻¹ * μ) * ∫ r in Ioo (0 : ℝ) 1,
          (((1 / 2) * g r + (1 / 2) * (g r * Real.cos (2 * μ * r))) -
            (1 / (2 * μ)) * (shellBump r * r * Real.sin (2 * μ * r))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      dsimp only [F, shell1D, g]
      rw [radH_sq_eq_radEig1D hμ hr.1]
      unfold radEig1D
      have hc2 : Real.cos (2 * μ * r) = 2 * Real.cos (μ * r) ^ 2 - 1 := by
        rw [show 2 * μ * r = 2 * (μ * r) by ring, Real.cos_two_mul]
      have hs2 : Real.sin (2 * μ * r) = 2 * Real.sin (μ * r) * Real.cos (μ * r) := by
        rw [show 2 * μ * r = 2 * (μ * r) by ring, Real.sin_two_mul]
      rw [hc2, hs2]
      have hμe : muRoot j = μ := rfl; simp only [hμe]
      have := hr.1.ne'; have := hμ.ne'; field_simp; ring
    rw [hcongr]; congr 1
    refine (integral_sub (h1.add h2) h3).trans ?_
    congr 1
    · exact (integral_add h1 h2).trans (by rw [integral_const_mul, integral_const_mul])
    · exact integral_const_mul _ _
  rw [hrew]
  have hibp_osc : |∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r)| ≤ Bg / (2 * μ) := by
    have heq : ∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r) =
        -(1 / (2 * μ)) * ∫ r in Ioo (0 : ℝ) 1, deriv g r * Real.sin (2 * μ * r) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r => g r * (Real.sin (2 * μ * r) / (2 * μ)))
        (f' := fun r => deriv g r * (Real.sin (2 * μ * r) / (2 * μ)) +
          g r * Real.cos (2 * μ * r))
        (fun r _ => by
          have ha := (hg_sm.differentiable (by simp) r).hasDerivAt
          have hb := ((Real.hasDerivAt_sin (2 * μ * r)).comp r
            ((hasDerivAt_id r).const_mul (2 * μ))).div_const (2 * μ)
          refine (ha.mul hb).congr_deriv ?_; dsimp only [Function.comp_apply]; have :=
            hμ.ne'; field_simp)
        (((hg_d1.continuous.mul ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).div_const _)).add
            (hg_sm.continuous.mul (Real.continuous_cos.comp
              (continuous_const.mul continuous_id)))).intervalIntegrable 0 1)
      have hg0 : g 0 = 0 := by simp [g]
      have hg1 : g 1 = 0 := by simp [g, shellBump_zero_outside (r := 1) (Or.inr (by norm_num))]
      rw [hg0, hg1, zero_mul, zero_mul, sub_self, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo] at hftc
      have hi1 : IntegrableOn (fun r => deriv g r * (Real.sin (2 * μ * r) / (2 * μ)))
          (Ioo 0 1) volume :=
        (((hg_d1.continuous.mul ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).div_const _)).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
      have hi2 : IntegrableOn (fun r => g r * Real.cos (2 * μ * r)) (Ioo 0 1) volume :=
        (((hg_sm.continuous.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
      rw [integral_add hi1 hi2] at hftc
      have hpull : ∫ r in Ioo (0 : ℝ) 1, deriv g r * (Real.sin (2 * μ * r) / (2 * μ)) =
          (1 / (2 * μ)) * ∫ r in Ioo (0 : ℝ) 1, deriv g r * Real.sin (2 * μ * r) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
      linarith
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * μ))]
    have hbd : |∫ r in Ioo (0 : ℝ) 1, deriv g r * Real.sin (2 * μ * r)| ≤ Bg := by
      have hi : IntegrableOn (fun r => deriv g r * Real.sin (2 * μ * r)) (Ioo 0 1) volume :=
        (((hg_d1.continuous.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
      calc |∫ r in Ioo (0 : ℝ) 1, deriv g r * Real.sin (2 * μ * r)|
          ≤ ∫ r in Ioo (0 : ℝ) 1, ‖deriv g r * Real.sin (2 * μ * r)‖ := by
            exact abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioo (0 : ℝ) 1, Bg := setIntegral_mono_on hi.norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun r hr => by
              rw [Real.norm_eq_abs, abs_mul]
              calc |deriv g r| * |Real.sin (2 * μ * r)| ≤ Bg * 1 :=
                    mul_le_mul (le_trans (show _ ≤
                      _ by simpa [Real.norm_eq_abs] using hMg r (Ioo_subset_Icc_self hr))
                            (le_max_left _ _))
                      (Real.abs_sin_le_one _) (abs_nonneg _) (le_max_right _ _)
                _ = Bg := mul_one _
        _ = Bg := by
            rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
              ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    calc (1 / (2 * μ)) * _ ≤ (1 / (2 * μ)) * Bg := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = Bg / (2 * μ) := by ring
  have hsin_bd : |∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r)| ≤ 1 := by
    have hi : IntegrableOn (fun r => shellBump r * r * Real.sin (2 * μ * r)) (Ioo 0 1) volume :=
      (((((shellBump.contDiff (n := (⊤ : ℕ∞))).continuous.mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
          |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    calc |∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r)|
        ≤ ∫ r in Ioo (0 : ℝ) 1, ‖shellBump r * r * Real.sin (2 * μ * r)‖ := by
          exact abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) := setIntegral_mono_on hi.norm
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun r hr => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg shellBump.nonneg,
              abs_of_pos hr.1]
            exact mul_le_one₀ (mul_le_one₀ shellBump.le_one hr.1.le hr.2.le)
              (abs_nonneg _) (Real.abs_sin_le_one _)
      _ = 1 := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
            ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, mul_one]
  have herr : |(1 / 2) * (∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r)) -
      (1 / (2 * μ)) * (∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r))| ≤
      1 / 128 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * μ))]
    have h1 : (1 / 2) * |∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r)| +
        (1 / (2 * μ)) * |∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r)| ≤
        (Bg + 2) / μ := by
      calc _ ≤ (1 / 2) * (Bg / (2 * μ)) + (1 / (2 * μ)) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hibp_osc (by norm_num))
              (mul_le_mul_of_nonneg_left hsin_bd (by positivity))
        _ = (Bg + 2) / (4 * μ) := by have := hμ.ne'; field_simp; ring
        _ ≤ (Bg + 2) / μ := div_le_div_of_nonneg_left
            (by dsimp [Bg]; positivity) hμ (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ hμ]; linarith
  have hbrack : (1 : ℝ) / 128 ≤
      (1 / 2) * (∫ r in Ioo (0 : ℝ) 1, g r) +
        (1 / 2) * (∫ r in Ioo (0 : ℝ) 1, g r * Real.cos (2 * μ * r)) -
        (1 / (2 * μ)) * (∫ r in Ioo (0 : ℝ) 1, shellBump r * r * Real.sin (2 * μ * r)) := by
    linarith [(abs_le.mp herr).1, hmain_ge]
  have hpref : Real.sqrt (2 * c5) ≤ c5 * ((normPsi j)⁻¹ * μ) := by
    have hinv : (Real.sqrt (c5 / 2) * μ)⁻¹ ≤ (normPsi j)⁻¹ :=
      inv_anti₀ (normPsi_pos j) (normPsi_le j)
    have hmul : c5 * ((Real.sqrt (c5 / 2) * μ)⁻¹ * μ) ≤ c5 * ((normPsi j)⁻¹ * μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hμ.le) c5_pos.le
    refine le_trans (le_of_eq ?_) hmul
    rw [mul_inv, mul_assoc (Real.sqrt (c5 / 2))⁻¹, inv_mul_cancel₀ hμ.ne', mul_one]
    have hsq : (Real.sqrt (2 * c5)) ^ 2 = (c5 * (Real.sqrt (c5 / 2))⁻¹) ^ 2 := by
      have hc := c5_pos
      rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
    nlinarith [Real.sqrt_nonneg (2 * c5),
      mul_nonneg c5_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg (c5 / 2)))]
  rw [← mul_assoc]
  dsimp only [c0]
  calc Real.sqrt (2 * c5) / 128 = Real.sqrt (2 * c5) * (1 / 128) := by ring
    _ ≤ (c5 * ((normPsi j)⁻¹ * μ)) * _ :=
        mul_le_mul hpref hbrack (by norm_num)
          (mul_nonneg c5_pos.le (mul_nonneg (inv_nonneg.mpr (normPsi_pos j).le) hμ.le))

private noncomputable def sRoot (j : ℕ) : ℝ := (muRoot j) ^ ((1 : ℝ) / 12)

private theorem sRoot_pos (j : ℕ) : 0 < sRoot j := Real.rpow_pos_of_pos (muRoot_pos j) _

private theorem sRoot_pow12 (j : ℕ) : (sRoot j) ^ 12 = muRoot j := by
  unfold sRoot; rw [← Real.rpow_natCast, ← Real.rpow_mul (muRoot_pos j).le]; norm_num

private theorem sRoot_unbounded (R : ℝ) (jmin : ℕ) :
    ∃ j : ℕ, jmin < j ∧ R ≤ sRoot j := by
  let R0 : ℝ := max R 1
  obtain ⟨j1, hj1⟩ := exists_nat_gt (R0 ^ 12 / Real.pi)
  let j : ℕ := max (jmin + 1) j1
  refine ⟨j, lt_of_lt_of_le (Nat.lt_succ_self jmin) (le_max_left _ _), ?_⟩
  have hμ : R0 ^ 12 ≤ muRoot j := by
    have h1 := (muRoot_mem j).1
    have h2 := (div_lt_iff₀ Real.pi_pos).mp hj1
    have hle : (j1 : ℝ) ≤ j := Nat.cast_le.mpr (le_max_right _ _)
    nlinarith [Real.pi_pos]
  have hle : R0 ≤ sRoot j := by
    have := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ R0 ^ 12) hμ (by norm_num : (0 : ℝ) ≤
      1 / 12)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one (le_max_right R 1)),
      show ((12 : ℕ) : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at this
  exact (le_max_left R 1).trans hle

private theorem gliding_hump_witness {ν : ℕ → ℝ} {e : ℕ → L2B}
    (hν_anti : Antitone ν) (hν_tend : Tendsto ν atTop (nhds 0))
    (he_eig : ∀ k, dirichletT (e k) = ν k • e k)
    (he_comp : ∀ f : L2B, Tendsto (fun n => ∑ k ∈ Finset.range n, @inner ℝ L2B _ f (e k) • e k)
      atTop (nhds f)) :
    ∃ v : Eucl 5 → ℝ,
      MemLp v (ENNReal.ofReal 6) muB ∧
      MemH01 ball5 v ∧
      ¬ Tendsto (fun n => eLpNorm
          (fun x => spectralProj ball5 (fun k y => (e k : Eucl 5 → ℝ) y) n v x - v x)
          (ENNReal.ofReal 6) muB) atTop (nhds 0) := by
  let _ : IsFiniteMeasure muB := isFiniteMeasure_muB
  obtain ⟨Cgrad, Coff, hCg, hCo, hpd_bd, hoff_bd⟩ := shell_bounds
  obtain ⟨J0, c0, hc0, hdiag⟩ := shell_diag_lower
  let M0 : ℝ := 1 + 4 * (Real.sqrt volB + 1) / c0 + 4 * Coff / c0
  have hM0 : 1 < M0 := by
    have h1 : 0 < 4 * (Real.sqrt volB + 1) / c0 := by positivity
    have h2 : 0 < 4 * Coff / c0 := by positivity
    dsimp only [M0]; linarith
  let stepJ : ℕ → ℕ → ℕ := fun k prev =>
    Classical.choose (sRoot_unbounded
      (M0 * (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 1) * (muRoot prev) ^ 2) (max prev J0))
  let jSeq : ℕ → ℕ := fun k => Nat.rec (stepJ 0 J0) (fun m prev => stepJ (m + 1) prev) k
  have hj_ge_J0 : ∀ k, J0 ≤ jSeq k := by
    intro k; cases k with
    | zero =>
      exact (le_max_right J0 J0).trans
        (Classical.choose_spec (sRoot_unbounded _ (max J0 J0))).1.le
    | succ m =>
      exact (le_max_right (jSeq m) J0).trans
        (Classical.choose_spec (sRoot_unbounded _ (max (jSeq m) J0))).1.le
  have hj_succ : ∀ m, jSeq m < jSeq (m + 1) := fun m =>
    lt_of_le_of_lt (le_max_left _ _)
      (Classical.choose_spec (sRoot_unbounded _ (max (jSeq m) J0))).1
  have hj_mono : StrictMono jSeq := strictMono_nat_of_lt_succ hj_succ
  have hs_big : ∀ k, M0 * (2 : ℝ) ^ (k + 2) ≤ sRoot (jSeq k) := by
    intro k
    have h1 : ∀ prev : ℕ, M0 * (2 : ℝ) ^ (k + 2) ≤
        M0 * (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 1) * (muRoot prev) ^ 2 := fun prev => by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hm1 : (1 : ℝ) ≤ (muRoot prev) ^ 2 := by
        have := muRoot_gt_three prev; nlinarith
      calc M0 * (2 : ℝ) ^ (k + 2) = M0 * (2 : ℝ) ^ (k + 2) * 1 * 1 := by ring
        _ ≤ M0 * (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 1) * (muRoot prev) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk1 (by positivity)) hm1
              zero_le_one (by positivity)
    cases k with
    | zero => exact (h1 J0).trans (Classical.choose_spec (sRoot_unbounded _ _)).2
    | succ m => exact (h1 (jSeq m)).trans (Classical.choose_spec (sRoot_unbounded _ _)).2
  have hs_step : ∀ m, M0 * (2 : ℝ) ^ (m + 3) * ((m + 1 : ℕ) : ℝ) * (muRoot (jSeq m)) ^ 2 ≤
      sRoot (jSeq (m + 1)) := fun m => by
    have := (Classical.choose_spec (sRoot_unbounded
      (M0 * (2 : ℝ) ^ (m + 1 + 2) * (((m + 1 : ℕ) : ℝ) + 1) * (muRoot (jSeq m)) ^ 2)
      (max (jSeq m) J0))).2
    refine le_trans ?_ this
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1) (by positivity))
      (sq_nonneg _)
  let s : ℕ → ℝ := fun k => sRoot (jSeq k)
  let wt : ℕ → ℝ := fun k => ((s k) ^ 13)⁻¹
  have hs_pos : ∀ k, 0 < s k := fun k => sRoot_pos (jSeq k)
  have hs_ge1 : ∀ k, 1 ≤ s k := fun k =>
    (show (1 : ℝ) ≤ M0 * 2 ^ (k + 2) by
      calc (1 : ℝ) ≤ 1 * 1 := by norm_num
        _ ≤ M0 * 2 ^ (k + 2) := mul_le_mul hM0.le (one_le_pow₀ (by norm_num))
            zero_le_one (by positivity)).trans (hs_big k)
  have hwt_pos : ∀ k, 0 < wt k := fun k => inv_pos.mpr (pow_pos (hs_pos k) 13)
  have hs_inv_le : ∀ k, (s k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have h1 : (2 : ℝ) ^ k ≤ s k := calc
      (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ (k + 2) := by
        rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ M0 * (2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_right hM0.le (by positivity)
      _ ≤ s k := hs_big k
    rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) h1
  have hwt_le : ∀ k, wt k ≤ (1 / 2 : ℝ) ^ k := fun k =>
    (inv_anti₀ (hs_pos k) (le_self_pow₀ (hs_ge1 k) (by omega : 13 ≠ 0))).trans (hs_inv_le k)
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hwt_sum : Summable wt :=
    Summable.of_nonneg_of_le (fun k => (hwt_pos k).le) hwt_le hgeom
  have hsinv_sum : Summable (fun k : ℕ => (s k)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (hs_pos k).le) hs_inv_le hgeom
  let v : Eucl 5 → ℝ := fun x => ∑' k : ℕ, wt k * shell (jSeq k) x
  have hv_cont : Continuous v :=
    continuous_tsum (fun k => continuous_const.mul (shell_isTest (jSeq k)).1.continuous) hwt_sum
      fun k x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwt_pos k)]
        exact mul_le_of_le_one_right (hwt_pos k).le (shell_abs_le_one _ x)
  have hv_bd : ∀ x : Eucl 5, |v x| ≤ ∑' k : ℕ, wt k := fun x => by
    have hsm : Summable (fun k : ℕ => wt k * shell (jSeq k) x) :=
      Summable.of_norm_bounded hwt_sum fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwt_pos k)]
        exact mul_le_of_le_one_right (hwt_pos k).le (shell_abs_le_one _ x)
    calc |∑' k, wt k * shell (jSeq k) x|
        ≤ ∑' k, ‖wt k * shell (jSeq k) x‖ := norm_tsum_le_tsum_norm hsm.norm
      _ ≤ ∑' k, wt k := hsm.norm.tsum_le_tsum (fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwt_pos k)]
          exact mul_le_of_le_one_right (hwt_pos k).le (shell_abs_le_one _ x)) hwt_sum
  have hv_L6 : MemLp v (ENNReal.ofReal 6) muB :=
    MemLp.of_bound hv_cont.aestronglyMeasurable (∑' k, wt k)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hv_bd x)
  have hv_L2 : MemLp v 2 muB :=
    MemLp.of_bound hv_cont.aestronglyMeasurable (∑' k, wt k)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hv_bd x)
  let g : Fin 5 → Eucl 5 → ℝ := fun i x => ∑' k : ℕ, wt k * partialDeriv i (shell (jSeq k)) x
  have hgt_bd : ∀ (k : ℕ) (i : Fin 5) (x : Eucl 5),
      |wt k * partialDeriv i (shell (jSeq k)) x| ≤ Cgrad * (s k)⁻¹ := fun k i x => by
    rw [abs_mul, abs_of_pos (hwt_pos k)]
    calc wt k * |partialDeriv i (shell (jSeq k)) x|
        ≤ wt k * (Cgrad * muRoot (jSeq k)) :=
          mul_le_mul_of_nonneg_left (hpd_bd (jSeq k) i x) (hwt_pos k).le
      _ = Cgrad * (s k)⁻¹ := by
          dsimp only [wt, s]; rw [← sRoot_pow12 (jSeq k)]
          have := (sRoot_pos (jSeq k)).ne'; field_simp
  have hg_cont : ∀ i : Fin 5, Continuous (g i) := fun i =>
    continuous_tsum (fun k => continuous_const.mul
      (test_hasCompactSupport_partialDeriv i (shell_isTest (jSeq k))).1.continuous)
      (hsinv_sum.mul_left Cgrad)
      (fun k x => by rw [Real.norm_eq_abs]; exact hgt_bd k i x)
  have hg_L2 : ∀ i : Fin 5, MemLp (g i) 2 muB := fun i =>
    MemLp.of_bound (hg_cont i).aestronglyMeasurable (∑' k, Cgrad * (s k)⁻¹)
      (ae_of_all _ fun x => by
        have hsm : Summable (fun k => wt k * partialDeriv i (shell (jSeq k)) x) :=
          Summable.of_norm_bounded (hsinv_sum.mul_left Cgrad)
            (fun k => by rw [Real.norm_eq_abs]; exact hgt_bd k i x)
        rw [Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hsm.norm).trans
          (hsm.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hgt_bd k i x)
            (hsinv_sum.mul_left Cgrad)))
  let partV : ℕ → Eucl 5 → ℝ := fun n x => ∑ k ∈ Finset.range n, wt k * shell (jSeq k) x
  have hpart_test : ∀ n, IsTestFunction ball5 (partV n) := by
    intro n; induction n with
    | zero =>
      have h0 : partV 0 = 0 := by ext x; simp [partV]
      rw [h0]; exact isTest_zero
    | succ m ih =>
      have heq : partV (m + 1) = partV m + wt m • shell (jSeq m) := by
        ext x; simp [partV, Finset.sum_range_succ]
      rw [heq]; exact isTest_add ih (isTest_smul (wt m) (shell_isTest (jSeq m)))
  have hpart_pd : ∀ (n : ℕ) (i : Fin 5) (x : Eucl 5),
      partialDeriv i (partV n) x =
        ∑ k ∈ Finset.range n, wt k * partialDeriv i (shell (jSeq k)) x := by
    intro n i x; induction n with
    | zero =>
      have : partV 0 = 0 := by ext y; simp [partV]
      simp [this, partialDeriv]
    | succ m ih =>
      have heq : partV (m + 1) = partV m + wt m • shell (jSeq m) := by
        ext y; simp [partV, Finset.sum_range_succ]
      rw [heq, partialDeriv_add i
        (((hpart_test m).1.of_le (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero x)
        (((isTest_smul (wt m) (shell_isTest (jSeq m))).1.of_le
          (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x),
        partialDeriv_smul (wt m) i (((shell_isTest (jSeq m)).1.of_le
          (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x),
        ih, Finset.sum_range_succ]
  have hunif_to_L2 : ∀ (fn : ℕ → Eucl 5 → ℝ) (flim : Eucl 5 → ℝ) (b : ℕ → ℝ),
      Summable b → (∀ k, 0 ≤ b k) →
      (∀ x, flim x = ∑' k, fn k x) →
      (∀ k x, |fn k x| ≤ b k) →
      Tendsto (fun n => eLpNorm (fun x => (∑ k ∈ Finset.range n, fn k x) - flim x) 2 muB)
        atTop (nhds 0) := by
    intro fn flim b hbs hb_nn hfl hfb
    have htail : ∀ n x, |(∑ k ∈ Finset.range n, fn k x) - flim x| ≤
        ∑' k, b (k + n) := fun n x => by
      have hsm : Summable (fun k => fn k x) :=
        Summable.of_norm_bounded hbs (fun k => by rw [Real.norm_eq_abs]; exact hfb k x)
      rw [hfl x, abs_sub_comm, ← hsm.sum_add_tsum_nat_add n, add_sub_cancel_left]
      have hsm_sh : Summable (fun k => fn (k + n) x) := (summable_nat_add_iff n).mpr hsm
      have hb_sh : Summable (fun k => b (k + n)) := (summable_nat_add_iff n).mpr hbs
      exact (norm_tsum_le_tsum_norm hsm_sh.norm).trans
        (hsm_sh.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hfb (k + n) x) hb_sh)
    have htail_t : Tendsto (fun n => ∑' k, b (k + n)) atTop (nhds 0) := by
      have h1 : ∀ n, ∑' k, b (k + n) = (∑' k, b k) - ∑ k ∈ Finset.range n, b k := fun n => by
        linarith [hbs.sum_add_tsum_nat_add n]
      simp_rw [h1]
      simpa using (tendsto_const_nhds (x := ∑' k, b k)).sub hbs.hasSum.tendsto_sum_nat
    have hle : ∀ n, eLpNorm (fun x => (∑ k ∈ Finset.range n, fn k x) - flim x) 2 muB ≤
        (muB univ) ^ ((2 : ENNReal).toReal)⁻¹ * ENNReal.ofReal (∑' k, b (k + n)) := fun n =>
      eLpNorm_le_of_ae_bound (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact htail n x)
    have hrhs_t : Tendsto (fun n => (muB univ) ^ ((2 : ENNReal).toReal)⁻¹ *
        ENNReal.ofReal (∑' k, b (k + n))) atTop (nhds 0) := by
      have h0 : Tendsto (fun n => ENNReal.ofReal (∑' k, b (k + n))) atTop (nhds 0) := by
        have h0' : Tendsto (fun n => ENNReal.ofReal (∑' k : ℕ, b (k + n))) atTop
            (nhds (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp htail_t
        rwa [ENNReal.ofReal_zero] at h0'
      have hfin : (muB univ) ^ ((2 : ENNReal).toReal)⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simpa [muB] using volume_ball5_lt_top.ne)
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_t
      (fun _ => bot_le) hle
  have hv_conv : Tendsto (fun n => eLpNorm (fun x => partV n x - v x) 2 muB) atTop (nhds 0) :=
    hunif_to_L2 (fun k x => wt k * shell (jSeq k) x) v wt hwt_sum (fun k => (hwt_pos k).le)
      (fun _ => rfl) (fun k x => by
        rw [abs_mul, abs_of_pos (hwt_pos k)]
        exact mul_le_of_le_one_right (hwt_pos k).le (shell_abs_le_one _ x))
  have hg_conv : ∀ i : Fin 5,
      Tendsto (fun n => eLpNorm (fun x => partialDeriv i (partV n) x - g i x) 2 muB)
        atTop (nhds 0) := fun i => by
    simp_rw [fun n x => hpart_pd n i x]
    exact hunif_to_L2 (fun k x => wt k * partialDeriv i (shell (jSeq k)) x) (g i)
      (fun k => Cgrad * (s k)⁻¹) (hsinv_sum.mul_left Cgrad) (fun k =>
        mul_nonneg hCg.le (inv_nonneg.mpr (hs_pos k).le))
      (fun _ => rfl) (fun k x => hgt_bd k i x)
  have hv_h01 : IsH01WithGrad ball5 v g := by
    refine ⟨hv_L2, hg_L2, fun i φ hφ => ?_, partV, hpart_test, hv_conv, hg_conv⟩
    have hvt := (eLpNorm_tendsto_iff_toLp (fun n => test_memLp (hpart_test n) 2) hv_L2).mp hv_conv
    have hgt := (eLpNorm_tendsto_iff_toLp (fun n => test_memLp
      (test_hasCompactSupport_partialDeriv i (hpart_test n)) 2) (hg_L2 i)).mp (hg_conv i)
    have hdφ := test_hasCompactSupport_partialDeriv i hφ
    have h1 := Filter.Tendsto.inner (𝕜 := ℝ) hvt (tendsto_const_nhds (x :=
      (test_memLp hdφ 2).toLp (partialDeriv i φ)))
    have h2 := (Filter.Tendsto.inner (𝕜 := ℝ) hgt (tendsto_const_nhds (x :=
      (test_memLp hφ 2).toLp φ))).neg
    have hn : ∀ n, @inner ℝ L2B _ ((test_memLp (hpart_test n) 2).toLp (partV n))
        ((test_memLp hdφ 2).toLp (partialDeriv i φ)) =
        - @inner ℝ L2B _ ((test_memLp (test_hasCompactSupport_partialDeriv i (hpart_test n))
          2).toLp (partialDeriv i (partV n))) ((test_memLp hφ 2).toLp φ) := fun n => by
      rw [l2b_inner (test_memLp (hpart_test n) 2) (test_memLp hdφ 2),
        l2b_inner (test_memLp (test_hasCompactSupport_partialDeriv i (hpart_test n)) 2)
          (test_memLp hφ 2)]
      exact ibp_c1_test i ((hpart_test n).1.of_le (by simp)) hφ
    have heq := tendsto_nhds_unique h1 (h2.congr fun n => (hn n).symm)
    rw [← l2b_inner hv_L2 (test_memLp hdφ 2), ← l2b_inner (hg_L2 i) (test_memLp hφ 2)]
    exact heq
  have hv_rad : hv_L2.toLp v ∈ radSpan := by
    have hvt := (eLpNorm_tendsto_iff_toLp (fun n => test_memLp (hpart_test n) 2) hv_L2).mp hv_conv
    have hmem_n : ∀ n, (test_memLp (hpart_test n) 2).toLp (partV n) ∈ radSpan := by
      intro n; induction n with
      | zero =>
        have h0 : (test_memLp (hpart_test 0) 2).toLp (partV 0) = 0 :=
          Lp.ext_iff.mpr ((test_memLp (hpart_test 0) 2).coeFn_toLp.trans
            ((Lp.coeFn_zero ℝ 2 muB).trans (ae_of_all _ fun _ => by simp [partV])).symm)
        rw [h0]; exact Submodule.zero_mem _
      | succ m ih =>
        have heq : (test_memLp (hpart_test (m + 1)) 2).toLp (partV (m + 1)) =
            (test_memLp (hpart_test m) 2).toLp (partV m) +
              wt m • (test_memLp (shell_isTest (jSeq m)) 2).toLp (shell (jSeq m)) := by
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [partV, Finset.sum_range_succ])
        rw [heq]
        exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (shell_mem_radSpan (jSeq m)))
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hvt
      (Eventually.of_forall hmem_n)
  have hcoeff_ge : ∀ k : ℕ, (c0 / 2) * wt k ≤ |∫ x in ball5, v x * phi (jSeq k) x| := fun k => by
    have hvt := (eLpNorm_tendsto_iff_toLp (fun n => test_memLp (hpart_test n) 2) hv_L2).mp hv_conv
    have hlim := Filter.Tendsto.inner (𝕜 := ℝ) hvt (tendsto_const_nhds (x := phiLp (jSeq k)))
    rw [show @inner ℝ L2B _ (hv_L2.toLp v) (phiLp (jSeq k)) =
      ∫ x in ball5, v x * phi (jSeq k) x from l2b_inner hv_L2 (phi_mem_H01 (jSeq k)).1] at hlim
    have hpn_eq : ∀ n, @inner ℝ L2B _ ((test_memLp (hpart_test n) 2).toLp (partV n))
        (phiLp (jSeq k)) = ∑ l ∈ Finset.range n,
          wt l * ∫ x in ball5, shell (jSeq l) x * phi (jSeq k) x := fun n => by
      change @inner ℝ L2B _ ((test_memLp (hpart_test n) 2).toLp (partV n))
        ((phi_mem_H01 (jSeq k)).1.toLp (phi (jSeq k))) = _
      rw [l2b_inner (test_memLp (hpart_test n) 2) (phi_mem_H01 (jSeq k)).1]
      have h1 : (fun x => partV n x * phi (jSeq k) x) =
          fun x => ∑ l ∈ Finset.range n, wt l * (shell (jSeq l) x * phi (jSeq k) x) := by
        ext x; simp [partV, Finset.sum_mul, mul_assoc]
      rw [h1]
      refine (integral_finsetSum _ fun l _ => ?_).trans
        (Finset.sum_congr rfl fun l _ => integral_const_mul _ _)
      exact ((test_memLp (shell_isTest (jSeq l)) 2).integrable_mul
        (phi_mem_H01 (jSeq k)).1).const_mul _
    simp_rw [hpn_eq] at hlim
    refine ge_of_tendsto hlim.abs (eventually_atTop.mpr ⟨k + 1, fun n hn => ?_⟩)
    let term : ℕ → ℝ := fun l => wt l * ∫ x in ball5, shell (jSeq l) x * phi (jSeq k) x
    have hsplit : ∑ l ∈ Finset.range n, term l =
        (∑ l ∈ Finset.range k, term l) + term k + ∑ l ∈ Finset.Ico (k + 1) n, term l := by
      have h1 := (Finset.sum_range_add_sum_Ico term hn).symm
      rw [h1, Finset.sum_range_succ]
    have hmain : c0 * wt k ≤ term k := by
      dsimp only [term]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hdiag (jSeq k) (hj_ge_J0 k)) (hwt_pos k).le
    have hhead : |∑ l ∈ Finset.range k, term l| ≤ (c0 / 4) * wt k := by
      cases k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
        exact mul_nonneg (by positivity) (hwt_pos 0).le
      | succ m =>
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle_each : ∀ l ∈ Finset.range (m + 1),
            |term l| ≤ (c0 / (4 * ((m + 1 : ℕ) : ℝ))) * wt (m + 1) := fun l hl => by
          have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hμ_le : muRoot (jSeq l) ≤ muRoot (jSeq m) :=
            (hj_mono.monotone hlm |> fun h =>
              (eq_or_lt_of_le h).elim (fun e => by rw [e]) (fun lt => (muRoot_strictMono lt).le))
          have hwt1 : wt l ≤ 1 := (hwt_le l).trans (pow_le_one₀ (by norm_num) (by norm_num))
          dsimp only [term]; rw [abs_mul, abs_of_pos (hwt_pos l)]
          have h1 : wt l * |∫ x in ball5, shell (jSeq l) x * phi (jSeq (m + 1)) x| ≤
              Coff * (muRoot (jSeq m)) ^ 2 / (muRoot (jSeq (m + 1))) ^ 2 := by
            calc _ ≤ 1 * (Coff * (muRoot (jSeq l)) ^ 2 / (muRoot (jSeq (m + 1))) ^ 2) :=
                  mul_le_mul hwt1 (hoff_bd (jSeq l) (jSeq (m + 1))) (abs_nonneg _) zero_le_one
              _ ≤ Coff * (muRoot (jSeq m)) ^ 2 / (muRoot (jSeq (m + 1))) ^ 2 := by
                  rw [one_mul]; exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (muRoot_pos _).le hμ_le 2) hCo.le) (sq_nonneg _)
          refine h1.trans ?_
          dsimp only [wt, s]
          rw [← sRoot_pow12 (jSeq (m + 1)), ← pow_mul, show 12 * 2 = 11 + 13 by norm_num,
            pow_add, div_eq_mul_inv, mul_inv, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (sRoot_pos _).le 13))
          have hs11 : sRoot (jSeq (m + 1)) ≤ (sRoot (jSeq (m + 1))) ^ 11 :=
            le_self_pow₀ (hs_ge1 (m + 1)) (by omega)
          have hstep := hs_step m
          have hM_co : 4 * Coff / c0 ≤ M0 := by
            have : 0 ≤ 4 * (Real.sqrt volB + 1) / c0 := by positivity
            dsimp only [M0]; linarith
          have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := one_le_pow₀ (by norm_num)
          have hsk_ge : (4 * Coff / c0) * ((m + 1 : ℕ) : ℝ) * (muRoot (jSeq m)) ^ 2 ≤
              (sRoot (jSeq (m + 1))) ^ 11 := by
            refine le_trans ?_ (hstep.trans hs11)
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (sq_nonneg _)
            calc 4 * Coff / c0 = (4 * Coff / c0) * 1 := (mul_one _).symm
              _ ≤ M0 * (2 : ℝ) ^ (m + 3) := mul_le_mul hM_co hpow_ge zero_le_one (by positivity)
          rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (sRoot_pos _) 11)]
          have hc0_ne : c0 ≠ 0 := hc0.ne'
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have := mul_le_mul_of_nonneg_left hsk_ge (show (0 : ℝ) ≤ c0 / (4 * ((m + 1 : ℕ) : ℝ))
            by positivity)
          have hlhs_eq : (c0 / (4 * ((m + 1 : ℕ) : ℝ))) *
              ((4 * Coff / c0) * ((m + 1 : ℕ) : ℝ) * (muRoot (jSeq m)) ^ 2) =
              Coff * (muRoot (jSeq m)) ^ 2 := by field_simp
          linarith
        calc ∑ l ∈ Finset.range (m + 1), |term l|
            ≤ ∑ _ ∈ Finset.range (m + 1), (c0 / (4 * ((m + 1 : ℕ) : ℝ))) * wt (m + 1) :=
              Finset.sum_le_sum hle_each
          _ = (c0 / 4) * wt (m + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
    have htail : |∑ l ∈ Finset.Ico (k + 1) n, term l| ≤ (c0 / 4) * wt k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_tail : ∀ l, k + 1 ≤ l →
          |term l| ≤ (c0 / 4) * wt k * (1 / 2 : ℝ) ^ (l - k) := fun l hkl => by
        have hcs : |∫ x in ball5, shell (jSeq l) x * phi (jSeq k) x| ≤ Real.sqrt volB := by
          have hm := test_memLp (shell_isTest (jSeq l)) 2
          rw [← l2b_inner hm (phi_mem_H01 (jSeq k)).1]
          have hsn : ‖hm.toLp (shell (jSeq l))‖ ≤ Real.sqrt volB := by
            refine Real.le_sqrt_of_sq_le ?_
            refine (l2b_norm_sq hm).trans_le ?_
            calc ∫ x in ball5, (shell (jSeq l) x) ^ 2 ≤ ∫ _ in ball5, (1 : ℝ) :=
                  setIntegral_mono_on hm.integrable_sq
                    (integrableOn_const (hs := volume_ball5_lt_top.ne)) ball5_meas fun x _ => by
                      rw [← sq_abs]
                      exact (sq_le_sq' (by linarith [abs_nonneg (shell (jSeq l) x)])
                        (shell_abs_le_one _ x)).trans_eq (one_pow 2)
              _ = volB := by rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_one]; rfl
          calc |@inner ℝ L2B _ (hm.toLp _) (phiLp (jSeq k))|
              ≤ ‖hm.toLp _‖ * ‖phiLp (jSeq k)‖ := abs_real_inner_le_norm _ _
            _ ≤ Real.sqrt volB := by rw [phiLp_norm, mul_one]; exact hsn
        have hpred : k ≤ l - 1 := by omega
        have hsucc_l : l = (l - 1) + 1 := by omega
        have hμ_ge : muRoot (jSeq k) ≤ muRoot (jSeq (l - 1)) :=
          (eq_or_lt_of_le hpred).elim (fun e => by rw [e])
            (fun lt => (muRoot_strictMono (hj_mono lt)).le)
        have hsl_ge : (4 * (Real.sqrt volB + 1) / c0) * (2 : ℝ) ^ (l - k) * (s k) ^ 13 ≤
            (s l) ^ 13 := by
          have h1 : (4 * (Real.sqrt volB + 1) / c0) * (2 : ℝ) ^ (l - k) * (s k) ^ 24 ≤ s l := by
            have hstep : M0 * (2 : ℝ) ^ (l + 2) * (muRoot (jSeq (l - 1))) ^ 2 ≤ s l := by
              have hs0 := hs_step (l - 1)
              rw [show l - 1 + 3 = l + 2 by omega, ← hsucc_l] at hs0
              have hm1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
              have hmp : 0 ≤ M0 * (2 : ℝ) ^ (l + 2) :=
                mul_nonneg (zero_le_one.trans hM0.le) (by positivity)
              exact (mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right hmp hm1) (sq_nonneg _)).trans hs0
            refine le_trans ?_ hstep
            have hs24 : (s k) ^ 24 = (muRoot (jSeq k)) ^ 2 := by
              dsimp only [s]; rw [show 24 = 12 * 2 by norm_num, pow_mul, sRoot_pow12]
            rw [hs24]
            have hM1 : 4 * (Real.sqrt volB + 1) / c0 ≤ M0 := by
              have : 0 ≤ 4 * Coff / c0 := by positivity
              dsimp only [M0]; linarith
            have hp2 : (2 : ℝ) ^ (l - k) ≤ (2 : ℝ) ^ (l + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul (mul_le_mul hM1 hp2 (by positivity) (by positivity))
              (pow_le_pow_left₀ (muRoot_pos _).le hμ_ge 2) (sq_nonneg _) (by positivity)
          have h13_24 : (s k) ^ 13 ≤ (s k) ^ 24 :=
            pow_le_pow_right₀ (hs_ge1 k) (by omega)
          have hsl_13 : s l ≤ (s l) ^ 13 := le_self_pow₀ (hs_ge1 l) (by omega)
          exact (mul_le_mul_of_nonneg_left h13_24 (by positivity)).trans (h1.trans hsl_13)
        have hwt_l : wt l ≤ (c0 / (4 * (Real.sqrt volB + 1))) * wt k * (1 / 2 : ℝ) ^ (l - k) := by
          have h2p : (0 : ℝ) < (2 : ℝ) ^ (l - k) := by positivity
          dsimp only [wt]
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2p]
          have hden_pos : (0 : ℝ) < 4 * (Real.sqrt volB + 1) := by positivity
          have hlhs_pos : (0 : ℝ) <
              (4 * (Real.sqrt volB + 1) / c0) * (2 : ℝ) ^ (l - k) * (s k) ^ 13 :=
            mul_pos (mul_pos (div_pos hden_pos hc0) h2p) (pow_pos (hs_pos k) 13)
          have hinv := inv_anti₀ hlhs_pos hsl_ge
          rw [mul_inv, mul_inv, inv_div] at hinv
          calc ((s l) ^ 13)⁻¹ * (2 : ℝ) ^ (l - k)
              ≤ (c0 / (4 * (Real.sqrt volB + 1)) * ((2 : ℝ) ^ (l - k))⁻¹ * ((s k) ^ 13)⁻¹) *
                  (2 : ℝ) ^ (l - k) := mul_le_mul_of_nonneg_right hinv h2p.le
            _ = c0 / (4 * (Real.sqrt volB + 1)) * ((s k) ^ 13)⁻¹ := by
                have := h2p.ne'; field_simp
        dsimp only [term]; rw [abs_mul, abs_of_pos (hwt_pos l)]
        calc wt l * |∫ x in ball5, shell (jSeq l) x * phi (jSeq k) x|
            ≤ (c0 / (4 * (Real.sqrt volB + 1)) * wt k * (1 / 2 : ℝ) ^ (l - k)) *
                (Real.sqrt volB + 1) :=
              mul_le_mul hwt_l (hcs.trans (by linarith)) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (hwt_pos k).le) (by positivity))
          _ = (c0 / 4) * wt k * (1 / 2 : ℝ) ^ (l - k) := by
              have : Real.sqrt volB + 1 ≠ 0 := by positivity
              field_simp
      have hgeom_sum : ∑ l ∈ Finset.Ico (k + 1) n, (1 / 2 : ℝ) ^ (l - k) ≤ 1 := by
        have hbij : ∑ l ∈ Finset.Ico (k + 1) n, (1 / 2 : ℝ) ^ (l - k) =
            ∑ m ∈ Finset.range (n - (k + 1)), (1 / 2 : ℝ) ^ (m + 1) := by
          refine Finset.sum_bij (fun l _ => l - (k + 1))
            (fun l hl => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega))
            (fun a ha b hb h => by
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
            (fun m hm => ⟨m + (k + 1), Finset.mem_Ico.mpr
              ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
            (fun l hl => by congr 1; have := Finset.mem_Ico.mp hl; omega)
        rw [hbij]
        have hclosed : ∀ M : ℕ, ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) =
            1 - (1 / 2 : ℝ) ^ M := by
          intro M; induction M with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        rw [hclosed]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n - (k + 1))]
      calc ∑ l ∈ Finset.Ico (k + 1) n, |term l|
          ≤ ∑ l ∈ Finset.Ico (k + 1) n, (c0 / 4) * wt k * (1 / 2 : ℝ) ^ (l - k) :=
            Finset.sum_le_sum fun l hl => hterm_tail l (Finset.mem_Ico.mp hl).1
        _ = (c0 / 4) * wt k * ∑ l ∈ Finset.Ico (k + 1) n, (1 / 2 : ℝ) ^ (l - k) := by
            rw [← Finset.mul_sum]
        _ ≤ (c0 / 4) * wt k * 1 :=
              mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg (by positivity) (hwt_pos k).le)
        _ = (c0 / 4) * wt k := mul_one _
    rw [hsplit]
    have hl1 := (abs_le.mp hhead).1
    have hl2 := (abs_le.mp htail).1
    have hpos_sum : (c0 / 2) * wt k ≤
        (∑ l ∈ Finset.range k, term l) + term k + ∑ l ∈ Finset.Ico (k + 1) n, term l := by
      linarith
    exact hpos_sum.trans (le_abs_self _)
  refine ⟨v, hv_L6, ⟨g, hv_h01⟩, fun hconv => ?_⟩
  let w : ℕ → Eucl 5 → ℝ := fun k => (e k : Eucl 5 → ℝ)
  have hev := (tendsto_order.mp hconv).2 (ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.mpr (by norm_num))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (c0 * cL6))
  let k : ℕ := max N0 K
  have hjk_ge : N0 ≤ jSeq k := (le_max_left N0 K).trans (hj_mono.id_le k)
  obtain ⟨a, b, hma, hab, hblk⟩ :=
    spectral_block_radial hν_anti hν_tend he_eig he_comp (jSeq k)
  have ha_ge : N0 ≤ a := hjk_ge.trans hma
  have hb_ge : N0 ≤ b := ha_ge.trans hab.le
  have h1 : eLpNorm (fun x => spectralProj ball5 w b v x - v x) (ENNReal.ofReal 6) muB ≤
      ENNReal.ofReal (1 / 2) := (hN0 b hb_ge).le
  have h2 : eLpNorm (fun x => spectralProj ball5 w a v x - v x) (ENNReal.ofReal 6) muB ≤
      ENNReal.ofReal (1 / 2) := (hN0 a ha_ge).le
  have hup : eLpNorm (fun x => spectralProj ball5 w b v x - spectralProj ball5 w a v x)
      (ENNReal.ofReal 6) muB ≤ ENNReal.ofReal 1 := by
    have heq : (fun x => spectralProj ball5 w b v x - spectralProj ball5 w a v x) =
        fun x => (spectralProj ball5 w b v x - v x) + -(spectralProj ball5 w a v x - v x) := by
      ext x; ring
    have hasm : ∀ n, AEStronglyMeasurable (fun x => spectralProj ball5 w n v x - v x) muB :=
      fun n => (Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun l _ =>
        (Lp.aestronglyMeasurable (e l)).const_mul _).sub hv_L6.aestronglyMeasurable
    have hp1 : 1 ≤ ENNReal.ofReal 6 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [heq]
    refine (eLpNorm_add_le (hasm b) (hasm a).neg hp1).trans ?_
    rw [eLpNorm_neg]
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hlo : ENNReal.ofReal ((c0 * cL6 / 2) * s k) ≤
      eLpNorm (fun x => spectralProj ball5 w b v x - spectralProj ball5 w a v x)
        (ENNReal.ofReal 6) muB := by
    rw [eLpNorm_congr_ae (hblk v hv_L2 hv_rad)]
    let α : ℝ := ∫ y in ball5, v y * phi (jSeq k) y
    have hsm : eLpNorm (fun x => α * phi (jSeq k) x) (ENNReal.ofReal 6) muB =
        ENNReal.ofReal |α| * eLpNorm (phi (jSeq k)) (ENNReal.ofReal 6) muB := by
      exact (eLpNorm_const_smul (μ := muB) (p := ENNReal.ofReal 6) α (phi (jSeq k))).trans
        (by rw [Real.enorm_eq_ofReal_abs])
    rw [hsm]
    refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (hcoeff_ge k))
      (phi_L6_lower (jSeq k)))
    have hcl6p : 0 < cL6 := cL6_pos
    have hwtp : 0 < wt k := hwt_pos k
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change c0 * cL6 / 2 * sRoot (jSeq k) =
      c0 / 2 * ((sRoot (jSeq k)) ^ 13)⁻¹ * (cL6 * (sRoot (jSeq k)) ^ 14)
    have := (sRoot_pos (jSeq k)).ne'
    field_simp
  have hle_real : (c0 * cL6 / 2) * s k ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (hlo.trans hup)
  have hs_gt : 2 / (c0 * cL6) < s k := by
    have h1 : (K : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have hK_le : K ≤ k := le_max_right N0 K
      have hnat : k < 2 ^ (k + 2) := by
        have := Nat.lt_two_pow_self (n := k)
        exact this.trans (Nat.pow_lt_pow_right (by omega) (by omega))
      exact_mod_cast hK_le.trans hnat.le
    calc 2 / (c0 * cL6) < (K : ℝ) := hK
      _ ≤ 1 * (2 : ℝ) ^ (k + 2) := by rw [one_mul]; exact h1
      _ ≤ M0 * (2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_right hM0.le (by positivity)
      _ ≤ s k := hs_big k
  have hprod_gt : 1 < (c0 * cL6 / 2) * s k := by
    have hc_pos : 0 < c0 * cL6 := mul_pos hc0 cL6_pos
    have := (div_lt_iff₀ hc_pos).mp hs_gt
    nlinarith
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455034.main) := by
  intro hmain
  obtain ⟨ν, e, _, hν_anti, hν_tend, he_eig, _, he_comp, heigsys⟩ :=
    eigensystem_of_principal_simple principal_eigenspace_simple
  obtain ⟨v, hv_L6, hv_h01, hnot⟩ := gliding_hump_witness hν_anti hν_tend he_eig he_comp
  exact hnot (hmain 5 2 ball5 6 (fun k => -(ν k)⁻¹) (fun k x => (e k : Eucl 5 → ℝ) x)
    ball5_isBoundedCmDomain (by norm_num) (by norm_num) (by norm_num) heigsys v hv_L6 hv_h01)
