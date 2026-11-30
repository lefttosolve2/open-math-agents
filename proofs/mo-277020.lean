import OMAStatements.S_mo_277020

-- Problem: mo-277020 (statement written in this run, statements/mo-277020.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace OMA.Mo277020

variable {E : Type*} [NormedAddCommGroup E]
variable {k : ℕ}

noncomputable def bound (W : Fin k → E) : ℝ := ∑ j, ‖W j‖

theorem bound_nonneg (W : Fin k → E) : 0 ≤ bound W :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_bound (W : Fin k → E) (i : Fin k) : ‖W i‖ ≤ bound W := by
  classical
  exact Finset.single_le_sum (f := fun j => ‖W j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

variable [InnerProductSpace ℝ E]

noncomputable def peak (hk : 1 ≤ k) (W : Fin k → E) (x : E) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => inner ℝ (W i) x)

def region (W : Fin k → E) (j : Fin k) : Set E :=
  {x | ∀ i : Fin k, i ≠ j → inner ℝ (W i) x < inner ℝ (W j) x}

noncomputable def winner (W : Fin k → E) (x : E) : E :=
  ∑ j, (region W j).indicator (fun _ => W j) x

theorem le_peak (hk : 1 ≤ k) (W : Fin k → E) (x : E) (i : Fin k) :
    inner ℝ (W i) x ≤ peak hk W x :=
  Finset.le_sup' (fun i => inner ℝ (W i) x) (Finset.mem_univ i)

theorem exists_peak (hk : 1 ≤ k) (W : Fin k → E) (x : E) :
    ∃ j, peak hk W x = inner ℝ (W j) x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => inner ℝ (W i) x)
  exact ⟨j, hj⟩

theorem peak_eq (hk : 1 ≤ k) (W : Fin k → E) {x : E} {j : Fin k} (hj : x ∈ region W j) :
    peak hk W x = inner ℝ (W j) x := by
  refine le_antisymm (Finset.sup'_le _ _ ?_) (le_peak hk W x j)
  intro i _
  by_cases hi : i = j
  · simp [hi]
  · exact (hj i hi).le

theorem peak_sub_le (hk : 1 ≤ k) (W : Fin k → E) (x y : E) :
    peak hk W x - peak hk W y ≤ bound W * ‖x - y‖ := by
  obtain ⟨i, hi⟩ := exists_peak hk W x
  calc
    peak hk W x - peak hk W y ≤ inner ℝ (W i) (x - y) := by
      rw [hi, inner_sub_right]
      linarith [le_peak hk W y i]
    _ ≤ ‖W i‖ * ‖x - y‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ bound W * ‖x - y‖ := mul_le_mul_of_nonneg_right (norm_le_bound W i) (norm_nonneg _)

theorem peak_lip (hk : 1 ≤ k) (W : Fin k → E) :
    LipschitzWith ⟨bound W, bound_nonneg W⟩ (peak hk W) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  constructor
  · change -(bound W * ‖x - y‖) ≤ _
    rw [norm_sub_rev x y]
    linarith [peak_sub_le hk W y x]
  · exact peak_sub_le hk W x y

theorem norm_peak (hk : 1 ≤ k) (W : Fin k → E) (x : E) :
    ‖peak hk W x‖ ≤ bound W * ‖x‖ := by
  obtain ⟨i, hi⟩ := exists_peak hk W x
  rw [hi, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_bound W i) (norm_nonneg _))

theorem winner_eq (W : Fin k → E) {x : E} {j : Fin k} (hj : x ∈ region W j) :
    winner W x = W j := by
  classical
  unfold winner
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hj _
  · intro i _ hi
    apply Set.indicator_of_notMem
    intro h
    exact (not_lt_of_gt (hj i hi)) (h j hi.symm)
  · simp

theorem local_peak (hk : 1 ≤ k) (W : Fin k → E) {a : ℝ → E} {t : ℝ}
    (ha : ContinuousAt a t) {j : Fin k} (hj : a t ∈ region W j) :
    (fun s => peak hk W (a s)) =ᶠ[𝓝 t] (fun s => inner ℝ (W j) (a s)) := by
  have hh : ∀ᶠ s in 𝓝 t, ∀ i : Fin k, i ≠ j →
      inner ℝ (W i) (a s) < inner ℝ (W j) (a s) := by
    rw [eventually_all]
    intro i
    by_cases hi : i = j
    · simp [hi]
    · have hci : ContinuousAt (fun s => inner ℝ (W i) (a s)) t :=
        (innerSL ℝ (W i)).continuous.continuousAt.comp ha
      have hcj : ContinuousAt (fun s => inner ℝ (W j) (a s)) t :=
        (innerSL ℝ (W j)).continuous.continuousAt.comp ha
      simpa [hi] using hci.eventually_lt hcj (hj i hi)
  filter_upwards [hh] with s hs
  exact peak_eq hk W (x := a s) (j := j) hs

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_region (W : Fin k → E) (j : Fin k) : MeasurableSet (region W j) := by
  have h : region W j = ⋂ (i : Fin k) (_ : i ≠ j),
      {x | inner ℝ (W i) x < inner ℝ (W j) x} := by ext; simp [region]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (continuous_const.inner continuous_id).measurable
      (continuous_const.inner continuous_id).measurable

variable [SecondCountableTopology E]

theorem measurable_winner (W : Fin k → E) : Measurable (winner W) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurable_region W i)

end OMA.Mo277020

namespace OMA.Mo277020

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rotX (t : ℝ) (z : E × E) : E := Real.cos t • z.1 + Real.sin t • z.2

noncomputable def rotY (t : ℝ) (z : E × E) : E := -Real.sin t • z.1 + Real.cos t • z.2

theorem norm_mix (z : E × E) {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    ‖a • z.1 + b • z.2‖ ≤ r * (‖z.1‖ + ‖z.2‖) := by
  calc
    _ ≤ ‖a • z.1‖ + ‖b • z.2‖ := norm_add_le _ _
    _ = |a| * ‖z.1‖ + |b| * ‖z.2‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ r * (‖z.1‖ + ‖z.2‖) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem norm_mix_sub (z : E × E) {a b c d r : ℝ}
    (ha : |a - c| ≤ r) (hb : |b - d| ≤ r) :
    ‖(a • z.1 + b • z.2) - (c • z.1 + d • z.2)‖ ≤ r * (‖z.1‖ + ‖z.2‖) := by
  convert norm_mix z ha hb using 2
  rw [sub_smul, sub_smul]
  abel

theorem norm_rotX (t : ℝ) (z : E × E) : ‖rotX t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  simpa [rotX] using norm_mix z (Real.abs_cos_le_one t) (Real.abs_sin_le_one t)

theorem norm_rotY (t : ℝ) (z : E × E) : ‖rotY t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  simpa [rotY] using norm_mix z (a := -Real.sin t) (by simpa using Real.abs_sin_le_one t)
    (Real.abs_cos_le_one t)

theorem norm_rotX_sub (s t : ℝ) (z : E × E) :
    ‖rotX s z - rotX t z‖ ≤ |s - t| * (‖z.1‖ + ‖z.2‖) :=
  norm_mix_sub z (Real.abs_cos_sub_cos_le s t) (Real.abs_sin_sub_sin_le s t)

theorem norm_rotY_sub (s t : ℝ) (z : E × E) :
    ‖rotY s z - rotY t z‖ ≤ |s - t| * (‖z.1‖ + ‖z.2‖) := by
  apply norm_mix_sub
  · rw [show -Real.sin s - -Real.sin t = -(Real.sin s - Real.sin t) by ring, abs_neg]
    exact Real.abs_sin_sub_sin_le s t
  · exact Real.abs_cos_sub_cos_le s t

theorem deriv_rotX (z : E × E) : HasDerivAt (fun t => rotX t z) z.2 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const z.1).add
    ((Real.hasDerivAt_sin 0).smul_const z.2)
  change HasDerivAt (fun t => rotX t z)
    (-Real.sin (0 : ℝ) • z.1 + Real.cos (0 : ℝ) • z.2) 0 at h
  simpa using h

theorem deriv_rotY (z : E × E) : HasDerivAt (fun t => rotY t z) (-z.1) 0 := by
  have h := (((Real.hasDerivAt_sin 0).neg).smul_const z.1).add
    ((Real.hasDerivAt_cos 0).smul_const z.2)
  change HasDerivAt (fun t => rotY t z)
    (-Real.cos (0 : ℝ) • z.1 + -Real.sin (0 : ℝ) • z.2) 0 at h
  simpa using h

variable {k : ℕ}

noncomputable def rotIntegrand (hk : 1 ≤ k) (W : Fin k → E) (t : ℝ) (z : E × E) : E :=
  peak hk W (rotX t z) • rotY t z

theorem norm_rotIntegrand (hk : 1 ≤ k) (W : Fin k → E) (t : ℝ) (z : E × E) :
    ‖rotIntegrand hk W t z‖ ≤ bound W * (‖z.1‖ + ‖z.2‖) ^ 2 := by
  rw [rotIntegrand, norm_smul, pow_two, ← mul_assoc]
  exact mul_le_mul
    ((norm_peak hk W _).trans (mul_le_mul_of_nonneg_left (norm_rotX t z) (bound_nonneg W)))
    (norm_rotY t z) (norm_nonneg _)
    (mul_nonneg (bound_nonneg W) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem lip_rotIntegrand (hk : 1 ≤ k) (W : Fin k → E) (z : E × E) :
    LipschitzWith (Real.nnabs (2 * bound W * (‖z.1‖ + ‖z.2‖) ^ 2))
      (fun t => rotIntegrand hk W t z) := by
  let r : ℝ := ‖z.1‖ + ‖z.2‖
  have hR : 0 ≤ r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hB := bound_nonneg W
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (by positivity)]
  change ‖rotIntegrand hk W s z - rotIntegrand hk W t z‖ ≤ 2 * bound W * r ^ 2 * |s - t|
  have hX : ‖peak hk W (rotX s z) - peak hk W (rotX t z)‖ ≤ bound W * (|s - t| * r) := by
    have h := (peak_lip hk W).dist_le_mul (rotX s z) (rotX t z)
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_rotX_sub s t z) hB)
  have hP : ‖peak hk W (rotX t z)‖ ≤ bound W * r :=
    (norm_peak hk W _).trans (mul_le_mul_of_nonneg_left (norm_rotX t z) hB)
  let a := peak hk W (rotX s z)
  let b := peak hk W (rotX t z)
  let u := rotY s z
  let v := rotY t z
  change ‖a • u - b • v‖ ≤ _
  have heq : a • u - b • v = (a - b) • u + b • (u - v) := by
    rw [sub_smul, smul_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖(a - b) • u‖ + ‖b • (u - v)‖ := norm_add_le _ _
    _ = ‖a - b‖ * ‖u‖ + ‖b‖ * ‖u - v‖ := by rw [norm_smul, norm_smul]
    _ ≤ bound W * (|s - t| * r) * r + (bound W * r) * (|s - t| * r) := by
      gcongr
      · exact norm_rotY s z
      · exact norm_rotY_sub s t z
    _ = _ := by ring

theorem deriv_rotIntegrand (hk : 1 ≤ k) (W : Fin k → E) {z : E × E}
    {j : Fin k} (hj : z.1 ∈ region W j) :
    HasDerivAt (fun t => rotIntegrand hk W t z)
      (inner ℝ (winner W z.1) z.2 • z.2 - peak hk W z.1 • z.1) 0 := by
  have h0 : rotX 0 z = z.1 := by simp [rotX]
  have h1 : rotY 0 z = z.2 := by simp [rotY]
  have hj' : rotX 0 z ∈ region W j := h0 ▸ hj
  have h := (innerSL ℝ (W j)).hasFDerivAt.comp_hasDerivAt 0 (deriv_rotX z)
  have hp : HasDerivAt (fun t => peak hk W (rotX t z)) (inner ℝ (W j) z.2) 0 :=
    h.congr_of_eventuallyEq (local_peak hk W (deriv_rotX z).continuousAt hj')
  have hd := hp.smul (deriv_rotY z)
  change HasDerivAt (fun t => rotIntegrand hk W t z)
    (peak hk W (rotX 0 z) • (-z.1) + inner ℝ (W j) z.2 • rotY 0 z) 0 at hd
  simpa [h0, h1, winner_eq W hj, smul_neg, sub_eq_add_neg, add_comm] using hd

end OMA.Mo277020

namespace OMA.Mo277020

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable abbrev gauss (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] : Measure E := stdGaussian E

theorem ae_inner_ne_zero {w : E} (hw : w ≠ 0) :
    ∀ᵐ x ∂(gauss E), inner ℝ w x ≠ 0 := by
  let L : E →L[ℝ] ℝ := innerSL ℝ w
  have hL : L ≠ 0 := by
    intro h
    have h' := DFunLike.congr_fun h w
    change inner ℝ w w = 0 at h'
    exact hw (inner_self_eq_zero.mp h')
  have hv : (Var[L; (gauss E)]).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian]
    exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hL)))
  have hm := IsGaussian.map_eq_gaussianReal (μ := (gauss E)) L
  let := nullSingletonClass_gaussianReal (μ := ∫ x, L x ∂(gauss E)) hv
  have h : (Measure.map L (gauss E)) {0} = 0 := by rw [hm, measure_singleton]
  rw [Measure.map_apply_of_aemeasurable L.continuous.measurable.aemeasurable
    (measurableSet_singleton _)] at h
  rw [ae_iff]
  have hs : {x : E | ¬ inner ℝ w x ≠ 0} = L ⁻¹' ({0} : Set ℝ) := by
    ext x
    change (¬ inner ℝ w x ≠ 0) ↔ inner ℝ w x = 0
    exact not_ne_iff
  rw [hs]
  exact h

theorem integrable_sq_norm : Integrable (fun x : E => ‖x‖ ^ 2) (gauss E) :=
  (IsGaussian.memLp_two_fun_id (μ := gauss E)).norm.integrable_sq

theorem integrable_sq_pair :
    Integrable (fun z : E × E => (‖z.1‖ + ‖z.2‖) ^ 2) ((gauss E).prod (gauss E)) := by
  have h := (IsGaussian.memLp_two_id (μ := gauss E)).norm
  exact ((h.comp_measurePreserving measurePreserving_fst).add
    (h.comp_measurePreserving measurePreserving_snd)).integrable_sq

theorem integral_inner_smul (w : E) :
    ∫ y, inner ℝ w y • y ∂(gauss E) = w := by
  have hI : Integrable (fun y => inner ℝ w y • y) (gauss E) := by
    refine (integrable_sq_norm.const_mul ‖w‖).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((continuous_const.inner continuous_id).smul continuous_id).aestronglyMeasurable
    · rw [norm_smul]
      calc
        ‖inner ℝ w y‖ * ‖y‖ ≤ (‖w‖ * ‖y‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖w‖ * ‖y‖ ^ 2 := by ring
  apply ext_inner_left ℝ
  intro v
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  change L (∫ y, inner ℝ w y • y ∂(gauss E)) = L w
  rw [← L.integral_comp_comm hI]
  calc
    (∫ y, L (inner ℝ w y • y) ∂(gauss E)) =
        ∫ y, inner ℝ w y * inner ℝ v y ∂(gauss E) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change L (inner ℝ w y • y) = inner ℝ w y * inner ℝ v y
        rw [L.map_smul]
        rfl
    _ = L w := by
      have h := covarianceBilin_apply (μ := gauss E)
        (IsGaussian.memLp_two_id (μ := gauss E)) w v
      have hmean : (∫ y : E, id y ∂(gauss E)) = 0 := integral_id_stdGaussian
      rw [covarianceBilin_stdGaussian, hmean] at h
      change inner ℝ w v = _ at h
      change _ = inner ℝ v w
      rw [real_inner_comm w v]
      simpa using h.symm

end OMA.Mo277020

namespace OMA.Mo277020

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {k : ℕ}

theorem ae_region (hk : 1 ≤ k) (W : Fin k → E) (hW : Pairwise (fun i j => W i ≠ W j)) :
    ∀ᵐ x ∂(gauss E), ∃ j, x ∈ region W j := by
  have hne : ∀ᵐ x ∂(gauss E), ∀ i j : Fin k, i ≠ j → inner ℝ (W i) x ≠ inner ℝ (W j) x := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [ae_inner_ne_zero (sub_ne_zero.mpr (hW hij))] with x hx
      simp only [inner_sub_left, sub_ne_zero] at hx
      exact fun _ => hx
  filter_upwards [hne] with x hx
  obtain ⟨j, hj⟩ := exists_peak hk W x
  refine ⟨j, fun i hi => ?_⟩
  apply lt_of_le_of_ne _ (hx i j hi)
  rw [← hj]
  exact le_peak hk W x i

theorem integral_peak_smul (hk : 1 ≤ k) (W : Fin k → E)
    (hW : Pairwise (fun i j => W i ≠ W j)) :
    (∫ x, peak hk W x • x ∂(gauss E)) = ∫ x, winner W x ∂(gauss E) := by
  let μ := gauss E
  let ρ := μ.prod μ
  let F := rotIntegrand hk W
  let G : E × E → E := fun z =>
    inner ℝ (winner W z.1) z.2 • z.2 - peak hk W z.1 • z.1
  have hc := (peak_lip hk W).continuous
  have hF (t : ℝ) : Continuous (F t) := by
    have hr : Continuous (fun z : E × E => (ContinuousLinearMap.rotation t) z) :=
      (ContinuousLinearMap.rotation t).continuous
    exact (hc.comp hr.fst).smul hr.snd
  have hG : Measurable G := by
    exact ((((measurable_winner W).comp measurable_fst).inner measurable_snd).smul measurable_snd).sub
      ((hc.measurable.comp measurable_fst).smul measurable_fst)
  have h0 : Integrable (F 0) ρ :=
    (integrable_sq_pair.const_mul (bound W)).mono' (hF 0).aestronglyMeasurable
      (ae_of_all _ (norm_rotIntegrand hk W 0))
  have hreg : ∀ᵐ z : E × E ∂ρ, ∃ j, z.1 ∈ region W j :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_region hk W hW)
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := ρ) (F := F) (F' := G) (x₀ := (0 : ℝ)) (s := Set.univ)
    (bound := fun z : E × E => 2 * bound W * (‖z.1‖ + ‖z.2‖) ^ 2)
    univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) h0
    hG.aestronglyMeasurable
    (ae_of_all _ fun z => (lip_rotIntegrand hk W z).lipschitzOnWith)
    (integrable_sq_pair.const_mul (2 * bound W))
    (hreg.mono fun z ⟨j, hj⟩ => deriv_rotIntegrand hk W hj)
  -- Rotation invariance makes the integral independent of the angle.
  let H : E × E → E := fun z => peak hk W z.1 • z.2
  have hH : Continuous H := (hc.comp continuous_fst).smul continuous_snd
  have hconst : (fun t => ∫ z, F t z ∂ρ) = fun _ : ℝ => ∫ z, H z ∂ρ := by
    funext t
    have hr := IsGaussian.map_rotation_eq_self (μ := μ) integral_id_stdGaussian t
    have hm := integral_map (μ := ρ) (ContinuousLinearMap.rotation t).continuous.measurable.aemeasurable
      (f := H) hH.aestronglyMeasurable
    change Measure.map (ContinuousLinearMap.rotation t) ρ = ρ at hr
    rw [hr] at hm
    exact hm.symm
  have hh := hd.2
  rw [hconst] at hh
  have hzero : (∫ z, G z ∂ρ) = 0 := hh.unique (hasDerivAt_const 0 _)
  have hright : Integrable (fun z : E × E => peak hk W z.1 • z.1) ρ := by
    refine (integrable_sq_pair.const_mul (bound W)).mono'
      ((hc.comp continuous_fst).smul continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_smul]
    calc
      _ ≤ (bound W * ‖z.1‖) * ‖z.1‖ :=
        mul_le_mul_of_nonneg_right (norm_peak hk W z.1) (norm_nonneg _)
      _ = bound W * ‖z.1‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) 2)
        (bound_nonneg W)
  have hleft : Integrable (fun z : E × E => inner ℝ (winner W z.1) z.2 • z.2) ρ := by
    apply (hd.1.add hright).congr
    exact ae_of_all _ fun z => sub_add_cancel _ _
  change (∫ z, inner ℝ (winner W z.1) z.2 • z.2 - peak hk W z.1 • z.1 ∂ρ) = 0 at hzero
  rw [integral_sub hleft hright] at hzero
  -- Fubini and the identity covariance evaluate the derivative contribution.
  have hl : (∫ z : E × E, inner ℝ (winner W z.1) z.2 • z.2 ∂ρ) =
      ∫ x, winner W x ∂μ := by
    rw [integral_prod _ hleft]
    exact integral_congr_ae (ae_of_all _ fun x => integral_inner_smul (winner W x))
  have hr : (∫ z : E × E, peak hk W z.1 • z.1 ∂ρ) = ∫ x, peak hk W x • x ∂μ := by
    rw [integral_prod _ hright]
    simp [integral_const]
  rw [hl, hr] at hzero
  exact (sub_eq_zero.mp hzero).symm

theorem integral_winner (W : Fin k → E) :
    (∫ x, winner W x ∂(gauss E)) = ∑ j, (gauss E).real (region W j) • W j := by
  unfold winner
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => integral_indicator_const _ (measurable_region W j)
  · exact fun j _ => (integrable_const (W j)).indicator (measurable_region W j)

end OMA.Mo277020

theorem OMA.solution : type_of% @OMA.S_mo_277020.main := by
  intro d k hk W hW
  exact (OMA.Mo277020.integral_peak_smul hk W hW).trans (OMA.Mo277020.integral_winner W)
