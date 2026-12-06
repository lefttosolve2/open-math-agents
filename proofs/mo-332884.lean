import OMAStatements.S_mo_332884

open MeasureTheory
open scoped ENNReal

namespace OMA.MO332884

theorem eLpNorm_indicator_two {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) (a : ℝ) :
    eLpNorm (s.indicator (fun _ => a)) 2 μ = ‖a‖ₑ * (μ s) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs,
    eLpNorm_const' a (by norm_num) (by norm_num), Measure.restrict_apply MeasurableSet.univ]
  simp

theorem packet_upper_eLpNorm {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (u : X → F) {a : ℝ} (ha : 0 ≤ a)
    (hzero : ∀ x ∉ s, u x = 0) (hbound : ∀ x ∈ s, ‖u x‖ ≤ a) :
    eLpNorm u 2 μ ≤ ‖a‖ₑ * (μ s) ^ (1 / 2 : ℝ) := by
  rw [← eLpNorm_indicator_two μ hs a]
  apply eLpNorm_mono
  intro x
  by_cases hx : x ∈ s
  · simpa [hx, Real.norm_of_nonneg ha] using hbound x hx
  · simp [hx, hzero x hx]

theorem packet_lower_eLpNorm {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) (u : X → F) {a : ℝ} (ha : 0 ≤ a)
    (hbound : ∀ x ∈ s, a ≤ ‖u x‖) :
    ‖a‖ₑ * (μ s) ^ (1 / 2 : ℝ) ≤ eLpNorm u 2 μ := by
  rw [← eLpNorm_indicator_two μ hs a]
  apply eLpNorm_mono
  intro x
  by_cases hx : x ∈ s
  · simpa [hx, Real.norm_of_nonneg ha] using hbound x hx
  · simp [hx]

end OMA.MO332884

namespace OMA.MO332884

theorem no_left_inverse_of_packet_bounds {D H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (embed residual : D → H) (u : ℕ → D)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (larger : ∀ n : ℕ, c * ((n : ℝ) + 1)^2 ≤ ‖embed (u n)‖)
    (smaller : ∀ n : ℕ, ‖residual (u n)‖ ≤ C * ((n : ℝ) + 1)) :
    ¬ ∃ inv : H →L[ℝ] H, ∀ d, inv (residual d) = embed d := by
  rintro ⟨inv, hinv⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (‖inv‖ * C / c)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hb := inv.le_opNorm (residual (u n))
  rw [hinv] at hb
  have hlarge := (larger n).trans (hb.trans (mul_le_mul_of_nonneg_left (smaller n) (norm_nonneg inv)))
  have hreduce : c * ((n : ℝ) + 1) ≤ ‖inv‖ * C := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hlarge]
  have hsmall := (div_lt_iff₀ hc).mp hn
  linarith [mul_pos hc (show (0 : ℝ) < 1 by norm_num)]

end OMA.MO332884

namespace OMA.MO332884
open MeasureTheory Metric

abbrev PacketSpace := EuclideanSpace ℝ (Fin 4)
abbrev PacketValue := EuclideanSpace ℝ (Fin 3)

noncomputable def unitBump : ContDiffBump (0 : PacketSpace) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def packetCenter (R : ℝ) : PacketSpace :=
  (3 * R) • EuclideanSpace.single (0 : Fin 4) 1

noncomputable def envelope (R : ℝ) (x : PacketSpace) : ℝ :=
  unitBump (R⁻¹ • (x - packetCenter R))

noncomputable def rotation (θ : ℝ) : PacketValue :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

noncomputable def packet (R k : ℝ) (x : PacketSpace) : PacketValue :=
  envelope R x • rotation (k * x 0)

theorem norm_rotation (θ : ℝ) : ‖rotation θ‖ = 1 := by
  have hn : ‖rotation θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [rotation, Fin.sum_univ_three, add_comm, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (rotation θ)]

theorem norm_packet (R k : ℝ) (x : PacketSpace) : ‖packet R k x‖ = envelope R x := by
  rw [packet, norm_smul, norm_rotation, mul_one, Real.norm_eq_abs, abs_of_nonneg]
  exact unitBump.nonneg

theorem envelope_eq_one_of_mem_ball {R : ℝ} (hR : 0 < R) {x : PacketSpace}
    (hx : x ∈ ball (packetCenter R) R) : envelope R x = 1 := by
  apply unitBump.one_of_mem_closedBall
  have hn : ‖x - packetCenter R‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  change dist (R⁻¹ • (x - packetCenter R)) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact (inv_mul_le_one₀ hR).mpr hn.le

theorem envelope_eq_zero_off_ball {R : ℝ} (hR : 0 < R) {x : PacketSpace}
    (hx : x ∉ ball (packetCenter R) (2 * R)) : envelope R x = 0 := by
  by_contra hn
  have hs : R⁻¹ • (x - packetCenter R) ∈ Function.support unitBump := hn
  rw [unitBump.support_eq] at hs
  change dist (R⁻¹ • (x - packetCenter R)) 0 < 2 at hs
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)] at hs
  apply hx
  rw [mem_ball, dist_eq_norm]
  exact (inv_mul_lt_iff₀ hR).mp hs |>.trans_eq (mul_comm _ _)

end OMA.MO332884

namespace OMA.MO332884
open MeasureTheory Metric
open scoped ENNReal

theorem norm_packetCenter {R : ℝ} (hR : 0 < R) : ‖packetCenter R‖ = 3 * R := by
  rw [packetCenter, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem packet_support_escapes {R : ℝ} (hR : 0 < R) {x : PacketSpace}
    (hx : x ∈ ball (packetCenter R) (2 * R)) : R < ‖x‖ := by
  have hd : ‖x - packetCenter R‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hx
  have ht := norm_sub_le x (x - packetCenter R)
  rw [sub_sub_cancel, norm_packetCenter hR] at ht
  linarith

theorem packet_lower_ball {R : ℝ} (hR : 0 < R) (k : ℝ) :
    ((volume : Measure PacketSpace) (ball (packetCenter R) R)) ^ (1 / 2 : ℝ) ≤
      eLpNorm (packet R k) 2 volume := by
  simpa using packet_lower_eLpNorm (volume : Measure PacketSpace) measurableSet_ball
    (packet R k) (by norm_num : (0 : ℝ) ≤ 1) (fun x hx => by rw [norm_packet, envelope_eq_one_of_mem_ball hR hx])

theorem rapidDecay_first_order {F : Type*} [NormedAddCommGroup F]
    (a : PacketSpace → F) (C : ℝ) (hC : ∀ x, (1 + ‖x‖) * ‖a x‖ ≤ C)
    {R : ℝ} (hR : 0 < R) {x : PacketSpace}
    (hx : x ∈ ball (packetCenter R) (2 * R)) : ‖a x‖ ≤ C / R := by
  apply (le_div_iff₀ hR).2
  have hs : R ≤ 1 + ‖x‖ := by linarith [packet_support_escapes hR hx]
  linear_combination hC x + (mul_le_mul_of_nonneg_right hs (norm_nonneg (a x)))

end OMA.MO332884

namespace OMA.MO332884

noncomputable abbrev axis (i : Fin 4) : PacketSpace := EuclideanSpace.single i 1

noncomputable def axisDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : PacketSpace → F) (x : PacketSpace) : F :=
  fderiv ℝ f x (axis i)

noncomputable def affineScale (R : ℝ) (x : PacketSpace) : PacketSpace :=
  R⁻¹ • (x - packetCenter R)

theorem hasFDerivAt_affineScale (R : ℝ) (x : PacketSpace) :
    HasFDerivAt (affineScale R) (R⁻¹ • ContinuousLinearMap.id ℝ PacketSpace) x := by
  exact ((hasFDerivAt_id x).sub_const (packetCenter R)).const_smul R⁻¹

theorem contDiff_affineScale (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (affineScale R) :=
  (contDiff_id.sub contDiff_const).const_smul _

theorem axisDerivative_affineScale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : PacketSpace → F) (hg : Differentiable ℝ g) (R : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (fun y => g (affineScale R y)) x =
      R⁻¹ • axisDerivative i g (affineScale R x) := by
  have h := (hg (affineScale R x)).hasFDerivAt.comp x (hasFDerivAt_affineScale R x)
  change fderiv ℝ (g ∘ affineScale R) x (axis i) = _
  rw [h.fderiv]
  simp [axisDerivative]

theorem axisDerivative_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : PacketSpace → F) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (i : Fin 4) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (axisDerivative i g) := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem envelope_axis_scale (R : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (envelope R) x =
      R⁻¹ * axisDerivative i unitBump (affineScale R x) :=
  by
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitBump : PacketSpace → ℝ) :=
      unitBump.contDiff
    exact axisDerivative_affineScale unitBump (hs.differentiable (by simp)) R i x

theorem envelope_second_axis_scale (R : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (axisDerivative i (envelope R)) x =
      R⁻¹ ^ 2 * axisDerivative i (axisDerivative i unitBump) (affineScale R x) := by
  have he : axisDerivative i (envelope R) = fun y =>
      R⁻¹ * axisDerivative i unitBump (affineScale R y) :=
    funext (envelope_axis_scale R i)
  rw [he]
  have hd := (axisDerivative_contDiff unitBump unitBump.contDiff i).differentiable
    (by simp)
  have hc : Differentiable ℝ (fun y => axisDerivative i unitBump (affineScale R y)) :=
    hd.comp ((contDiff_affineScale R).differentiable (by simp))
  change fderiv ℝ (fun y => R⁻¹ * axisDerivative i unitBump (affineScale R y)) x (axis i) = _
  rw [fderiv_const_mul (hc x)]
  change R⁻¹ * axisDerivative i (fun y => axisDerivative i unitBump (affineScale R y)) x = _
  rw [axisDerivative_affineScale _ hd]
  change R⁻¹ * (R⁻¹ * _) = _
  rw [pow_two, mul_assoc]

end OMA.MO332884

namespace OMA.MO332884
open Metric

theorem bumpDerivatives_bounded (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖axisDerivative i unitBump x‖ ≤ C ∧
      ‖axisDerivative i (axisDerivative i unitBump) x‖ ≤ C := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitBump : PacketSpace → ℝ) :=
    unitBump.contDiff
  have hc : HasCompactSupport (unitBump : PacketSpace → ℝ) := by
    change IsCompact (tsupport (unitBump : PacketSpace → ℝ))
    rw [unitBump.tsupport_eq]
    exact isCompact_closedBall (0 : PacketSpace) 2
  have hs₁ := axisDerivative_contDiff unitBump hs i
  have hs₂ := axisDerivative_contDiff (axisDerivative i unitBump) hs₁ i
  obtain ⟨C₁, h₁⟩ := hs₁.continuous.bounded_above_of_compact_support (HasCompactSupport.fderiv_apply ℝ hc (axis i))
  obtain ⟨C₂, h₂⟩ := hs₂.continuous.bounded_above_of_compact_support
    (HasCompactSupport.fderiv_apply ℝ (HasCompactSupport.fderiv_apply ℝ hc (axis i)) (axis i))
  exact ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x =>
    ⟨(h₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (h₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem envelopeDerivatives_bounded (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x,
      ‖axisDerivative i (envelope R) x‖ ≤ C / R ∧
      ‖axisDerivative i (axisDerivative i (envelope R)) x‖ ≤ C / R ^ 2 := by
  obtain ⟨C, hC, hb⟩ := bumpDerivatives_bounded i
  refine ⟨C, hC, fun R hR x => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb (affineScale R x)
  have hn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  constructor
  · rw [envelope_axis_scale, norm_mul, Real.norm_eq_abs, abs_of_nonneg hn, div_eq_mul_inv, mul_comm C]
    exact mul_le_mul_of_nonneg_left h₁ hn
  · rw [envelope_second_axis_scale, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      div_eq_mul_inv, inv_pow, mul_comm C]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end OMA.MO332884

namespace OMA.MO332884
open MeasureTheory Metric
open scoped ENNReal

noncomputable def ballNormConstant : ℝ := Real.sqrt (Real.pi ^ 2 / 2)

theorem ballNormConstant_pos : 0 < ballNormConstant := by
  unfold ballNormConstant
  positivity

theorem volume_ball_toReal_sqrt (y : PacketSpace) {R : ℝ} (hR : 0 ≤ R) :
    (((volume : Measure PacketSpace) (ball y R)) ^ (1 / 2 : ℝ)).toReal =
      R ^ 2 * ballNormConstant := by
  have hd : Module.finrank ℝ PacketSpace = 2 * 2 := by simp [PacketSpace]
  rw [← ENNReal.toReal_rpow, InnerProductSpace.volume_ball_of_dim_even hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, hd]
  rw [show Nat.factorial 2 = 2 by decide]
  norm_num only [Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
  rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rfl

theorem packet_lower_Lp {R k : ℝ} (hR : 0 < R) (u : Lp PacketValue 2 volume)
    (hu : (u : PacketSpace → PacketValue) =ᵐ[volume] packet R k) :
    R ^ 2 * ballNormConstant ≤ ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hu, ← volume_ball_toReal_sqrt _ hR.le]
  apply ENNReal.toReal_mono
  · rw [← eLpNorm_congr_ae hu]
    exact (Lp.eLpNorm_lt_top u).ne
  · exact packet_lower_ball hR k

theorem residual_upper_Lp (y : PacketSpace) (R : ℝ) (hR : 0 ≤ R)
    (u : Lp PacketValue 2 volume) (f : PacketSpace → PacketValue)
    (hu : (u : PacketSpace → PacketValue) =ᵐ[volume] f)
    (a : ℝ) (ha : 0 ≤ a) (hz : ∀ x ∉ ball y R, f x = 0)
    (hb : ∀ x ∈ ball y R, ‖f x‖ ≤ a) :
    ‖u‖ ≤ a * (R ^ 2 * ballNormConstant) := by
  have hf := packet_upper_eLpNorm (volume : Measure PacketSpace) measurableSet_ball f ha hz hb
  have hfinite : ‖a‖ₑ * ((volume : Measure PacketSpace) (ball y R)) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (measure_ball_lt_top.ne))
  have hre := ENNReal.toReal_mono hfinite hf
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg ha, volume_ball_toReal_sqrt y hR] at hre
  rw [Lp.norm_def, eLpNorm_congr_ae hu]
  exact hre

end OMA.MO332884

namespace OMA.MO332884
open OMA.S_mo_332884
open Metric
open scoped Matrix

theorem norm_lieBracket_le (a b : Coeff) : ‖lieBracket a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hid : ‖lieBracket a b‖ ^ 2 =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - (∑ j : Fin 3, a j * b j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq a,
      EuclideanSpace.real_norm_sq_eq b]
    simp [lieBracket, cross_apply, Fin.sum_univ_three]
    ring
  have hk : ‖lieBracket a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg (∑ j : Fin 3, a j * b j)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hk

theorem packet_tsupport_subset {R : ℝ} (hR : 0 < R) (k : ℝ) :
    tsupport (packet R k) ⊆ closedBall (packetCenter R) (2 * R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hout
  have hout' : x ∉ ball (packetCenter R) (2 * R) :=
    fun h => hout (ball_subset_closedBall h)
  apply hx
  rw [packet, envelope_eq_zero_off_ball hR hout', zero_smul]

theorem packet_hasCompactSupport {R : ℝ} (hR : 0 < R) (k : ℝ) :
    HasCompactSupport (packet R k) :=
  (isCompact_closedBall (packetCenter R) (2 * R)).of_isClosed_subset (isClosed_tsupport _) (packet_tsupport_subset hR k)

theorem axisDerivative_tsupport_subset {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 4) (f : PacketSpace → F) :
    tsupport (axisDerivative i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (axis i)

theorem packet_gribov_residual_eq_zero_off_closedBall
    (A : Fin 4 → Space → Coeff) {R : ℝ} (hR : 0 < R) (k spectralParam : ℝ)
    {x : Space} (hx : x ∉ closedBall (packetCenter R) (2 * R)) :
    gribov A (packet R k) x - spectralParam • packet R k x = 0 := by
  have hf : x ∉ tsupport (packet R k) := fun h => hx (packet_tsupport_subset hR k h)
  have hd (j : Fin 4) : x ∉ tsupport (axisDerivative j (packet R k)) :=
    fun h => hf (axisDerivative_tsupport_subset _ _ h)
  have hf₀ : packet R k x = 0 :=
    Function.notMem_support.mp fun h => hf (subset_closure h)
  have hd₀ (j : Fin 4) : coordinateDerivative j (packet R k) x = 0 := by
    change axisDerivative j (packet R k) x = 0
    rw [axisDerivative, fderiv_of_notMem_tsupport ℝ hf, ContinuousLinearMap.zero_apply]
  have hdd₀ (j : Fin 4) : coordinateDerivative j (coordinateDerivative j (packet R k)) x = 0 := by
    change axisDerivative j (axisDerivative j (packet R k)) x = 0
    rw [axisDerivative, fderiv_of_notMem_tsupport ℝ (hd j), ContinuousLinearMap.zero_apply]
  simp [gribov, hd₀, hdd₀, hf₀, lieBracket]

end OMA.MO332884

namespace OMA.MO332884

open scoped ContDiff

noncomputable abbrev waveFirst : PacketValue := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
noncomputable abbrev waveSecond : PacketValue := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

theorem rotation_as_smul (θ : ℝ) :
    rotation θ = Real.cos θ • waveFirst + Real.sin θ • waveSecond := by
  ext j
  fin_cases j <;> simp [rotation, waveFirst, waveSecond]

noncomputable def rotationTangent (θ : ℝ) : PacketValue :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0]

theorem rotationTangent_as_smul (θ : ℝ) :
    rotationTangent θ = -Real.sin θ • waveFirst + Real.cos θ • waveSecond := by
  ext j
  fin_cases j <;> simp [rotationTangent, waveFirst, waveSecond]

theorem norm_rotationTangent (θ : ℝ) : ‖rotationTangent θ‖ = 1 := by
  have hsq : ‖rotationTangent θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [rotationTangent, Fin.sum_univ_three]
  nlinarith [norm_nonneg (rotationTangent θ)]

noncomputable def wavePhase (k : ℝ) : PacketSpace →L[ℝ] ℝ :=
  k • PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0

theorem wavePhase_apply (k : ℝ) (x : PacketSpace) : wavePhase k x = k * x 0 := rfl

noncomputable def rotatingWave (k : ℝ) (x : PacketSpace) : PacketValue :=
  rotation (wavePhase k x)

noncomputable def tangentWave (k : ℝ) (x : PacketSpace) : PacketValue :=
  rotationTangent (wavePhase k x)

theorem rotatingWave_apply (k : ℝ) (x : PacketSpace) :
    rotatingWave k x = rotation (k * x 0) := rfl

theorem rotatingWave_formula (k : ℝ) :
    rotatingWave k = fun y =>
      Real.cos (wavePhase k y) • waveFirst + Real.sin (wavePhase k y) • waveSecond :=
  funext (fun y => rotation_as_smul (wavePhase k y))

theorem tangentWave_formula (k : ℝ) :
    tangentWave k = fun y =>
      -Real.sin (wavePhase k y) • waveFirst + Real.cos (wavePhase k y) • waveSecond :=
  funext (fun y => rotationTangent_as_smul (wavePhase k y))

theorem rotatingWave_contDiff (k : ℝ) : ContDiff ℝ ∞ (rotatingWave k) := by
  rw [rotatingWave_formula]
  have hp : ContDiff ℝ ∞ (wavePhase k) := (wavePhase k).contDiff
  exact (hp.cos.smul contDiff_const).add (hp.sin.smul contDiff_const)

theorem tangentWave_contDiff (k : ℝ) : ContDiff ℝ ∞ (tangentWave k) := by
  rw [tangentWave_formula]
  have hp : ContDiff ℝ ∞ (wavePhase k) := (wavePhase k).contDiff
  exact (hp.sin.neg.smul contDiff_const).add (hp.cos.smul contDiff_const)

theorem wavePhase_axis (k : ℝ) (i : Fin 4) :
    wavePhase k (axis i) = if i = 0 then k else 0 := by
  rw [wavePhase_apply]
  by_cases hi : i = 0
  · simp [axis, hi]
  · simp [axis, hi, Ne.symm hi]

theorem rotatingWave_axis (k : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (rotatingWave k) x = (if i = 0 then k else 0) • tangentWave k x := by
  have hd : HasFDerivAt (wavePhase k) (wavePhase k) x := (wavePhase k).hasFDerivAt
  have h := (hd.cos.smul_const waveFirst).add (hd.sin.smul_const waveSecond)
  change HasFDerivAt (fun y =>
    Real.cos (wavePhase k y) • waveFirst + Real.sin (wavePhase k y) • waveSecond) _ x at h
  rw [axisDerivative, rotatingWave_formula, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, tangentWave, rotationTangent_as_smul, smul_add, smul_smul,
    smul_eq_mul]
  rw [wavePhase_axis]
  rw [mul_comm (-Real.sin (wavePhase k x)), mul_comm (Real.cos (wavePhase k x))]

theorem tangentWave_axis (k : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (tangentWave k) x = (-(if i = 0 then k else 0)) • rotatingWave k x := by
  have hd : HasFDerivAt (wavePhase k) (wavePhase k) x := (wavePhase k).hasFDerivAt
  have h := (hd.sin.neg.smul_const waveFirst).add (hd.cos.smul_const waveSecond)
  change HasFDerivAt (fun y =>
    -Real.sin (wavePhase k y) • waveFirst + Real.cos (wavePhase k y) • waveSecond) _ x at h
  rw [axisDerivative, tangentWave_formula, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, rotatingWave, rotation_as_smul,
    smul_add, smul_smul, smul_eq_mul]
  rw [wavePhase_axis]
  simp only [neg_mul]
  rw [mul_comm (Real.cos (wavePhase k x)), mul_comm (Real.sin (wavePhase k x))]

theorem norm_rotatingWave_axis_le (k : ℝ) (i : Fin 4) (x : PacketSpace) :
    ‖axisDerivative i (rotatingWave k) x‖ ≤ |k| := by
  rw [rotatingWave_axis, norm_smul, tangentWave, norm_rotationTangent, mul_one, Real.norm_eq_abs]
  split_ifs <;> simp

theorem rotatingWave_second_axis (k : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (axisDerivative i (rotatingWave k)) x =
      (if i = 0 then -k ^ 2 else 0) • rotatingWave k x := by
  have hf : axisDerivative i (rotatingWave k) =
      fun y => (if i = 0 then k else 0) • tangentWave k y :=
    funext (rotatingWave_axis k i)
  have hd : DifferentiableAt ℝ (tangentWave k) x :=
    (tangentWave_contDiff k).differentiable (by simp) x
  rw [hf]
  change fderiv ℝ ((if i = 0 then k else 0) • tangentWave k) x (axis i) = _
  rw [fderiv_const_smul hd]
  change (if i = 0 then k else 0) • axisDerivative i (tangentWave k) x = _
  rw [tangentWave_axis, smul_smul]
  by_cases hi : i = 0 <;> simp [hi, pow_two, mul_neg]

theorem norm_rotatingWave (k : ℝ) (x : PacketSpace) :
    ‖rotatingWave k x‖ = 1 :=
  norm_rotation _

theorem sum_rotatingWave_second_axis (k : ℝ) (x : PacketSpace) :
    (∑ i : Fin 4, axisDerivative i (axisDerivative i (rotatingWave k)) x) =
      (-k ^ 2) • rotatingWave k x := by
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp [rotatingWave_second_axis]
  · intro i _ hi
    simp [rotatingWave_second_axis, hi]
  · simp

end OMA.MO332884

namespace OMA.MO332884
open OMA.S_mo_332884
open Metric

theorem axisDerivative_smul (a : PacketSpace → ℝ) (w : PacketSpace → PacketValue)
    (ha : Differentiable ℝ a) (hw : Differentiable ℝ w) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (fun y => a y • w y) x =
      a x • axisDerivative i w x + axisDerivative i a x • w x := by
  simp [axisDerivative, fderiv_fun_smul (ha x) (hw x)]

theorem envelope_contDiff (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (envelope R) := by
  exact (unitBump.contDiff (n := ⊤)).comp (contDiff_affineScale R)

theorem packet_contDiff (R k : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (packet R k) :=
  (envelope_contDiff R).smul (rotatingWave_contDiff k)

theorem packet_first_axis (R k : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (packet R k) x =
      envelope R x • axisDerivative i (rotatingWave k) x +
        axisDerivative i (envelope R) x • rotatingWave k x :=
  axisDerivative_smul _ _ ((envelope_contDiff _).differentiable (by simp))
    ((rotatingWave_contDiff _).differentiable (by simp)) _ _

theorem packet_second_axis (R k : ℝ) (i : Fin 4) (x : PacketSpace) :
    axisDerivative i (axisDerivative i (packet R k)) x =
      (if i = 0 then -k ^ 2 else 0) • packet R k x +
      (2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x +
      axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x := by
  have h₀ := (envelope_contDiff R).differentiable (by simp)
  have h₁ := (rotatingWave_contDiff k).differentiable (by simp)
  have h₀' := (axisDerivative_contDiff _ (envelope_contDiff R) i).differentiable (by simp)
  have h₁' := (axisDerivative_contDiff _ (rotatingWave_contDiff k) i).differentiable (by simp)
  rw [show axisDerivative i (packet R k) = _ from funext (packet_first_axis R k i)]
  have hs₁ : Differentiable ℝ (fun y => envelope R y • axisDerivative i (rotatingWave k) y) :=
    h₀.smul h₁'
  have hs₂ : Differentiable ℝ (fun y => axisDerivative i (envelope R) y • rotatingWave k y) :=
    h₀'.smul h₁
  change (fderiv ℝ (fun y => envelope R y • axisDerivative i (rotatingWave k) y +
    axisDerivative i (envelope R) y • rotatingWave k y) x) (axis i) = _
  rw [fderiv_fun_add (hs₁ x) (hs₂ x), add_apply]
  change axisDerivative i (fun y => envelope R y • axisDerivative i (rotatingWave k) y) x +
    axisDerivative i (fun y => axisDerivative i (envelope R) y • rotatingWave k y) x = _
  rw [axisDerivative_smul _ _ h₀ h₁', axisDerivative_smul _ _ h₀' h₁,
    rotatingWave_second_axis]
  change _ = (if i = 0 then -k ^ 2 else 0) • (envelope R x • rotatingWave k x) +
    (2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x +
    axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x
  rw [smul_smul, smul_smul, mul_comm (if i = 0 then -k ^ 2 else 0)]
  rw [two_mul, add_smul]
  abel

theorem gribov_residual_formula (A : Fin 4 → Space → Coeff) (R k : ℝ) (x : Space) :
    gribov A (packet R k) x - k ^ 2 • packet R k x =
      ∑ i : Fin 4, ( -( (2 * axisDerivative i (envelope R) x) •
        axisDerivative i (rotatingWave k) x +
        axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x)
        + lieBracket (A i x) (axisDerivative i (packet R k) x)) := by
  have hh (i : Fin 4) : coordinateDerivative i (coordinateDerivative i (packet R k)) x =
      (if i = 0 then -k ^ 2 else 0) • packet R k x +
      (2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x +
      axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x :=
    packet_second_axis R k i x
  have hm (i : Fin 4) : coordinateDerivative i (packet R k) x =
      axisDerivative i (packet R k) x := rfl
  simp only [gribov, hh, hm, neg_add]
  have hp (i : Fin 4) :
      -((if i = 0 then -k ^ 2 else 0 : ℝ) • packet R k x) =
        if i = 0 then k ^ 2 • packet R k x else 0 := by
    split_ifs <;> simp [neg_smul]
  simp_rw [hp]
  rw [show (∑ i : Fin 4,
      ((if i = 0 then k ^ 2 • packet R k x else 0) +
      -((2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x) +
      -(axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x) +
      lieBracket (A i x) (axisDerivative i (packet R k) x))) =
      (∑ i : Fin 4, if i = 0 then k ^ 2 • packet R k x else 0) +
      (∑ i : Fin 4, (-((2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x) +
      -(axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x) +
      lieBracket (A i x) (axisDerivative i (packet R k) x))) by
        simp only [Finset.sum_add_distrib]
        abel]
  simp

end OMA.MO332884

namespace OMA.MO332884
open OMA.S_mo_332884
open Metric

theorem gribov_residual_bound (A : Fin 4 → Space → Coeff) (hA : ∀ j, RapidDecay (A j))
    (k : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x,
      ‖gribov A (packet R k) x - k ^ 2 • packet R k x‖ ≤ C / R := by
  choose C hC hder using envelopeDerivatives_bounded
  have hdec (i : Fin 4) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Space, (1 + ‖x‖) * ‖A i x‖ ≤ D := by
    simpa using hA i 1
  choose D hD hdec using hdec
  let B (i : Fin 4) := 2 * C i * |k| + C i + D i * (C i + |k|)
  have hB (i : Fin 4) : 0 ≤ B i := by
    dsimp only [B]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hC i)) (abs_nonneg _))
      (hC i)) (mul_nonneg (hD i) (add_nonneg (hC i) (abs_nonneg _)))
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB i, ?_⟩
  intro R hR x
  have hr : 0 < R := by linarith
  by_cases hx : x ∈ closedBall (packetCenter R) (2 * R)
  · have hx' : ‖x - packetCenter R‖ ≤ 2 * R := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hn := norm_sub_le x (x - packetCenter R)
    rw [sub_sub_cancel, norm_packetCenter hr] at hn
    have hfar : R ≤ ‖x‖ := by linarith
    have hsmall (i : Fin 4) : ‖A i x‖ ≤ D i / R := by
      apply (le_div_iff₀ hr).2
      calc
        ‖A i x‖ * R ≤ ‖A i x‖ * (1 + ‖x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ _ := by simpa only [mul_comm] using hdec i x
    have hw : ‖rotatingWave k x‖ = 1 := by rw [rotatingWave_apply, norm_rotation]
    have hz : ‖envelope R x‖ ≤ 1 := by
      change ‖unitBump (R⁻¹ • (x - packetCenter R))‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg unitBump.nonneg]
      exact unitBump.le_one
    have hsq : R ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hr.le]
    have hd₁ (i : Fin 4) :
        ‖axisDerivative i (envelope R) x‖ ≤ C i / R := (hder i R hr x).1
    have hd₂ (i : Fin 4) :
        ‖axisDerivative i (axisDerivative i (envelope R)) x‖ ≤ C i / R :=
      (hder i R hr x).2.trans (div_le_div_of_nonneg_left (hC i) hr hsq)
    have hfirst (i : Fin 4) : ‖axisDerivative i (packet R k) x‖ ≤ C i + |k| := by
      rw [packet_first_axis]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hw, mul_one]
      have hf := mul_le_mul hz (norm_rotatingWave_axis_le k i x) (norm_nonneg _) zero_le_one
      have hs : C i / R ≤ C i := (div_le_iff₀ hr).2 (by nlinarith [mul_nonneg (hC i) (sub_nonneg.mpr hR)])
      linarith [hf, (hd₁ i).trans hs]
    rw [gribov_residual_formula, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have hf := norm_add_le
      ((2 * axisDerivative i (envelope R) x) • axisDerivative i (rotatingWave k) x)
      (axisDerivative i (axisDerivative i (envelope R)) x • rotatingWave k x)
    rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      hw, mul_one] at hf
    have hwave := mul_le_mul (mul_le_mul_of_nonneg_left (hd₁ i) (by norm_num : (0 : ℝ) ≤ 2))
      (norm_rotatingWave_axis_le k i x) (norm_nonneg _) (mul_nonneg (by norm_num) (div_nonneg (hC i) hr.le))
    have hb := (norm_lieBracket_le (A i x) _).trans
      (mul_le_mul (hsmall i) (hfirst i) (norm_nonneg _) (div_nonneg (hD i) hr.le))
    dsimp [B]
    have he : (2 * C i * |k| + C i + D i * (C i + |k|)) / R =
        2 * (C i / R) * |k| + C i / R + D i / R * (C i + |k|) := by ring
    rw [he]
    linarith [hd₂ i]
  · rw [packet_gribov_residual_eq_zero_off_closedBall A hr k (k ^ 2) hx, norm_zero]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hB i) hr.le

end OMA.MO332884

namespace OMA.MO332884
open MeasureTheory Metric OMA.S_mo_332884

theorem positive_in_spectrum {A : Fin 4 → Space → Coeff} (hA : ∀ i, RapidDecay (A i))
    (T : Realization A) {spectralParam : ℝ} (hspectralParam : 0 < spectralParam) : inRealSpectrum T spectralParam := by
  let k := Real.sqrt spectralParam
  have hk : k ^ 2 = spectralParam := Real.sq_sqrt hspectralParam.le
  obtain ⟨C, hC, hb⟩ := gribov_residual_bound A hA k
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR (n : ℕ) : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp (n : ℕ) : 0 < R n := lt_of_lt_of_le zero_lt_one (hR n)
  have he (n : ℕ) := T.extendsTests (packet (R n) k) (packet_contDiff _ _) (packet_hasCompactSupport (hp n) k)
  choose u hu₀ hu₁ using he
  have hshift (n : ℕ) : (shifted T spectralParam (u n) : Space → Coeff) =ᵐ[volume]
      (fun x => gribov A (packet (R n) k) x - k ^ 2 • packet (R n) k x) := by
    have hs : shifted T spectralParam (u n) = T.operator (u n) - spectralParam • (u n).val := rfl
    rw [hs]
    have h := Lp.coeFn_sub (T.operator (u n)) (spectralParam • (u n).val)
    have hsm := Lp.coeFn_smul spectralParam (u n).val
    filter_upwards [h, hsm, hu₀ n, hu₁ n] with x hx hxsm hx₀ hx₁
    simp only [Pi.sub_apply] at hx
    rw [hx]
    simp only [Pi.smul_apply] at hxsm
    rw [hxsm, hx₀, hx₁, hk]
  have hlarge (n : ℕ) : ballNormConstant * ((n : ℝ) + 1)^2 ≤ ‖(u n).val‖ := by
    simpa [R, mul_comm] using packet_lower_Lp (hp n) (u n).val (hu₀ n)
  have hsmall (n : ℕ) : ‖shifted T spectralParam (u n)‖ ≤ 9 * C * ballNormConstant * ((n : ℝ) + 1) := by
    have hz (x : Space) (hx : x ∉ ball (packetCenter (R n)) (3 * R n)) :
        gribov A (packet (R n) k) x - k ^ 2 • packet (R n) k x = 0 := by
      apply packet_gribov_residual_eq_zero_off_closedBall A (hp n)
      intro hc
      apply hx
      rw [mem_ball]
      have hc' := mem_closedBall.mp hc
      linarith [hp n]
    have hh := residual_upper_Lp (packetCenter (R n)) (3 * R n) (by positivity)
      (shifted T spectralParam (u n)) _ (hshift n) (C / R n) (by positivity) hz
      (fun x _ => hb (R n) (hR n) x)
    convert hh using 1
    change 9 * C * ballNormConstant * R n = C / R n * ((3 * R n)^2 * ballNormConstant)
    field_simp [ne_of_gt (hp n)]
    <;> ring
  intro hres
  obtain ⟨inv, hi, _⟩ := hres
  exact no_left_inverse_of_packet_bounds (fun u : T.domain => u.val)
    (shifted T spectralParam) u ballNormConstant_pos (mul_nonneg (mul_nonneg (by norm_num) hC) ballNormConstant_pos.le)
    hlarge hsmall ⟨inv, hi⟩

end OMA.MO332884

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332884.main) := by
  rintro ⟨A, hA, _, T, _, _, _, ε, hε, hi⟩
  have hr : 0 < ε / 2 := by positivity
  have hnear : |ε / 2| < ε := by rw [abs_of_pos hr]; linarith
  have hm := OMA.MO332884.positive_in_spectrum (fun i => (hA i).2) T hr
  exact hr.ne' (hi _ hnear hm)

