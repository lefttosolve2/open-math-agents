import OMAStatements.S_mo_435305

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace SlitDiskAux

open OMA.S_mo_435305

noncomputable def horizontalBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def verticalBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def eta (x : ℝ) : ℝ := horizontalBump x

lemma eta_smooth : ContDiff ℝ ∞ eta := horizontalBump.contDiff

lemma eta_compact : HasCompactSupport eta := horizontalBump.hasCompactSupport

lemma eta_bounds (x : ℝ) : 0 ≤ eta x ∧ eta x ≤ 1 :=
  ⟨horizontalBump.nonneg, horizontalBump.le_one⟩

lemma eta_zero {x : ℝ} (h : 1 / 4 ≤ |x - 1 / 2|) : eta x = 0 :=
  horizontalBump.zero_of_le_dist (by simpa [horizontalBump, Real.dist_eq] using h)

lemma vertical_zero {x : ℝ} (h : 1 ≤ |x|) : verticalBump x = 0 :=
  verticalBump.zero_of_le_dist (by simpa [verticalBump, Real.dist_eq] using h)

lemma vertical_at_zero : verticalBump 0 = 1 :=
  verticalBump.one_of_mem_closedBall (by norm_num [verticalBump, Metric.mem_closedBall])

def upper : Set Plane := {p | 0 < p.2}

lemma upper_measurable : MeasurableSet upper := measurableSet_lt measurable_const measurable_snd

noncomputable def step (a : ℝ → ℝ) (p : Plane) : ℝ :=
  upper.indicator (a ∘ Prod.fst) p

lemma step_measurable {a : ℝ → ℝ} (ha : Continuous a) : Measurable (step a) :=
  (ha.measurable.comp measurable_fst).indicator upper_measurable

lemma step_at (a : ℝ → ℝ) (x y : ℝ) : step a (x, y) = if 0 < y then a x else 0 := rfl

lemma step_bound {a : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ x, ‖a x‖ ≤ C)
    (p : Plane) : ‖step a p‖ ≤ C := by
  rcases p with ⟨x, y⟩
  rw [step_at]
  split
  · exact ha x
  · simpa using hC

lemma eta_bound (x : ℝ) : ‖eta x‖ ≤ 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (eta_bounds x).1] using (eta_bounds x).2

lemma eta_deriv_continuous : Continuous (deriv eta) :=
  eta_smooth.continuous_deriv (by simp)

lemma compact_norm_bound {E : Type} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.image hf.norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_left _ _

lemma disk_contained : disk ⊆ Metric.closedBall (0 : Plane) 1 := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 < 1 at hp
  have hx : |p.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by norm_num)
  have hy : |p.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by norm_num)
  simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    using And.intro hx hy

lemma slit_measurable : MeasurableSet slitDisk := by
  have h₁ : MeasurableSet disk := by
    change MeasurableSet {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1}
    exact measurableSet_lt (by fun_prop) measurable_const
  have h₂ : MeasurableSet {p : Plane | 0 ≤ p.1 ∧ p.2 = 0} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  exact h₁.diff h₂

lemma step_integrableOn {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖a x‖ ≤ C) : IntegrableOn (step a) slitDisk := by
  have : IsFiniteMeasure ((volume : Measure Plane).restrict slitDisk) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun _ hp => disk_contained hp.1)).trans_lt
      (isCompact_closedBall (0 : Plane) 1).measure_lt_top
  exact (integrable_const C).mono' (step_measurable ha).aestronglyMeasurable
    (Eventually.of_forall (step_bound hC hbound))

lemma partial_continuous {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : Plane) :
    Continuous (directionalDerivative e φ) :=
  (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

lemma partial_compact {φ : Plane → ℝ} (hφ : HasCompactSupport φ) (e : Plane) :
    HasCompactSupport (directionalDerivative e φ) := hφ.fderiv_apply ℝ e

lemma slice_x {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (t, y)) (directionalDerivative (1, 0) φ (x, y)) x := by
  have h : HasDerivAt (fun t : ℝ => ((t, y) : Plane)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact HasFDerivAt.comp_hasDerivAt x ((hφ.differentiable (by simp) (x, y)).hasFDerivAt) h

lemma slice_y {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x, t)) (directionalDerivative (0, 1) φ (x, y)) y := by
  have h : HasDerivAt (fun t : ℝ => ((x, t) : Plane)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact HasFDerivAt.comp_hasDerivAt y ((hφ.differentiable (by simp) (x, y)).hasFDerivAt) h

lemma integral_deriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, deriv f x) = 0 := by
  have hi : Integrable (deriv f) := (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  rw [← integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hi,
    compl_Ioi, hc.integral_Ioi_deriv_eq hf, hc.integral_Iic_deriv_eq hf, neg_add_cancel]

lemma step_times_test_integrable {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖a x‖ ≤ C) {g : Plane → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun p => step a p * g p) :=
  (hg.integrable_of_hasCompactSupport hgc).bdd_mul
    (step_measurable ha).aestronglyMeasurable (Eventually.of_forall (step_bound hC hbound))

lemma step_partial_y_integral {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ p : Plane, step eta p * directionalDerivative (0, 1) φ p) = -(∫ x : ℝ, eta x * φ (x, 0)) := by
  have hint := step_times_test_integrable eta_smooth.continuous zero_le_one eta_bound
    (partial_continuous hφ (0, 1)) (partial_compact hc (0, 1))
  change (∫ p : Plane, step eta p * directionalDerivative (0, 1) φ p
    ∂(volume.prod volume)) = _
  rw [integral_prod _ hint, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hiso : Isometry (fun y : ℝ => (x, y)) := by
    intro y z
    simp [Prod.edist_eq]
  have hsupp : HasCompactSupport (fun y : ℝ => φ (x, y)) :=
    hc.comp_isClosedEmbedding hiso.isClosedEmbedding
  have hslice : ContDiff ℝ 1 (fun y : ℝ => φ (x, y)) :=
    (hφ.of_le (by simp)).comp (by fun_prop)
  have heq : (fun y : ℝ => step eta (x, y) * directionalDerivative (0, 1) φ (x, y)) =
      (Ioi (0 : ℝ)).indicator (fun y => eta x * deriv (fun t => φ (x, t)) y) := by
    funext y
    rw [step_at, ← (slice_y hφ x y).deriv]
    by_cases hy : 0 < y <;> simp [Set.indicator, hy, mem_Ioi]
  change (∫ y : ℝ, step eta (x, y) * directionalDerivative (0, 1) φ (x, y)) = _
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    hsupp.integral_Ioi_deriv_eq hslice, mul_neg]

lemma step_partial_x_integral {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ p : Plane, step eta p * directionalDerivative (1, 0) φ p) =
      -(∫ p : Plane, step (deriv eta) p * φ p) := by
  obtain ⟨C, hC, hbound⟩ := compact_norm_bound eta_deriv_continuous eta_compact.deriv
  have hl := step_times_test_integrable eta_smooth.continuous zero_le_one eta_bound
    (partial_continuous hφ (1, 0)) (partial_compact hc (1, 0))
  have hr := step_times_test_integrable eta_deriv_continuous hC hbound hφ.continuous hc
  change (∫ p : Plane, step eta p * directionalDerivative (1, 0) φ p
    ∂(volume.prod volume)) = -(∫ p : Plane, step (deriv eta) p * φ p ∂(volume.prod volume))
  rw [integral_prod_symm _ hl, integral_prod_symm _ hr, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : 0 < y
  · simp only [step_at, if_pos hy]
    let f : ℝ → ℝ := fun x => φ (x, y)
    have hfsmooth : ContDiff ℝ ∞ f := hφ.comp (by fun_prop)
    have hproduct : ContDiff ℝ 1 (fun x => eta x * f x) :=
      (eta_smooth.mul hfsmooth).of_le (by simp)
    have hproduct_compact : HasCompactSupport (fun x => eta x * f x) :=
      eta_compact.mul_right
    have heq (x : ℝ) :
        deriv (fun t => eta t * f t) x =
          deriv eta x * f x + eta x * directionalDerivative (1, 0) φ (x, y) := by
      exact (((eta_smooth.differentiable (by simp) x).hasDerivAt).mul (slice_x hφ x y)).deriv
    have hzero := integral_deriv_zero hproduct hproduct_compact
    simp_rw [heq] at hzero
    have hi₁ : Integrable (fun x => deriv eta x * f x) :=
      (eta_deriv_continuous.mul hfsmooth.continuous).integrable_of_hasCompactSupport
        eta_compact.deriv.mul_right
    have hi₂ : Integrable (fun x => eta x * directionalDerivative (1, 0) φ (x, y)) :=
      (eta_smooth.continuous.mul ((partial_continuous hφ (1, 0)).comp
        (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport eta_compact.mul_right
    rw [integral_add hi₁ hi₂] at hzero
    change (∫ x, eta x * directionalDerivative (1, 0) φ (x, y)) = -(∫ x, deriv eta x * f x)
    linarith
  · simp [step_at, hy]

lemma partial_zero_outside {s : Set Plane} {φ : Plane → ℝ} (hs : tsupport φ ⊆ s)
    {p : Plane} (hp : p ∉ s) (e : Plane) : directionalDerivative e φ p = 0 := by
  unfold directionalDerivative
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hp (hs h))]
  rfl

noncomputable def exampleFunction : Sobolev slitDisk where
  value := step eta
  dx := step (deriv eta)
  dy := 0
  value_integrable := step_integrableOn eta_smooth.continuous zero_le_one eta_bound
  dx_integrable := by
    obtain ⟨C, hC, hbound⟩ := compact_norm_bound eta_deriv_continuous eta_compact.deriv
    exact step_integrableOn eta_deriv_continuous hC hbound
  dy_integrable := integrable_zero _ _ _
  weak_x := by
    intro φ hs hc hin
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [partial_zero_outside hin hp, mul_zero])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hin h)), mul_zero])]
    exact step_partial_x_integral hs hc
  weak_y := by
    intro φ hs hc hin
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [partial_zero_outside hin hp, mul_zero]), step_partial_y_integral hs hc]
    have hzero (x : ℝ) : eta x * φ (x, 0) = 0 := by
      by_cases hx : 0 ≤ x
      · have hnot : (x, (0 : ℝ)) ∉ tsupport φ := by
          intro hp
          exact (hin hp).2 ⟨hx, rfl⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · have he : eta x = 0 := eta_zero (by have := le_abs_self (1 / 2 - x); rw [abs_sub_comm] at this; linarith)
        rw [he, zero_mul]
    simp [hzero]

noncomputable def scale (n : ℕ) : ℝ := n + 4

noncomputable def narrowTest (n : ℕ) (p : Plane) : ℝ :=
  eta p.1 * verticalBump (scale n * p.2)

lemma scale_ge (n : ℕ) : 4 ≤ scale n := by
  unfold scale
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

lemma narrow_smooth (n : ℕ) : ContDiff ℝ ∞ (narrowTest n) := by
  unfold narrowTest
  exact (eta_smooth.comp (by fun_prop)).mul (verticalBump.contDiff.comp (by fun_prop))

lemma narrow_support (n : ℕ) :
    tsupport (narrowTest n) ⊆ Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ
      Metric.closedBall (0 : ℝ) (1 / 4) := by
  apply closure_minimal _ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  intro p hp
  have hnz : narrowTest n p ≠ 0 := hp
  constructor
  · rw [Metric.mem_closedBall, Real.dist_eq]
    by_contra! h
    exact hnz (by simp [narrowTest, eta_zero h.le])
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    by_contra! h
    have hscale := scale_ge n
    have hm : 1 ≤ |scale n * p.2| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hscale) (abs_nonneg p.2)]
    exact hnz (by simp [narrowTest, vertical_zero hm])

lemma narrow_compact (n : ℕ) : HasCompactSupport (narrowTest n) :=
  IsCompact.of_isClosed_subset
    ((isCompact_closedBall (1 / 2 : ℝ) (1 / 4)).prod (isCompact_closedBall (0 : ℝ) (1 / 4)))
    (isClosed_tsupport _) (narrow_support n)

lemma narrow_inside_disk (n : ℕ) : tsupport (narrowTest n) ⊆ disk := by
  intro p hp
  obtain ⟨hx, hy⟩ := narrow_support n hp
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
  have hx' : |p.1| ≤ 3 / 4 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hxx : p.1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs p.1]
    gcongr
  have hyy : p.2 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs p.2]
    gcongr
  change p.1 ^ 2 + p.2 ^ 2 < 1
  nlinarith

lemma ae_y_nonzero : ∀ᵐ p : Plane ∂volume, p.2 ≠ 0 := by
  change (volume : Measure Plane) {p | ¬ p.2 ≠ 0} = 0
  have he : {p : Plane | ¬ p.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext p
    simp
  rw [he]
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod, measure_singleton, mul_zero]

lemma narrow_integral_vanish {g : Plane → ℝ} (hg : Integrable g) :
    Tendsto (fun n => ∫ p : Plane, g p * narrowTest n p) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Plane)) (fun p => ‖g p‖)
    (f := fun _ => (0 : ℝ)) (F := fun n p => g p * narrowTest n p)
  simp only [integral_zero] at hh
  apply hh
  · intro n
    exact hg.aestronglyMeasurable.mul (narrow_smooth n).continuous.aestronglyMeasurable
  · exact hg.norm
  · intro n
    refine Eventually.of_forall fun p => ?_
    have hη := eta_bounds p.1
    have hb₀ : 0 ≤ verticalBump (scale n * p.2) := verticalBump.nonneg
    have hb₁ : verticalBump (scale n * p.2) ≤ 1 := verticalBump.le_one
    rw [norm_mul, Real.norm_eq_abs (narrowTest n p), narrowTest,
      abs_of_nonneg (mul_nonneg hη.1 hb₀)]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hη.2 hb₀ hb₁)
  · filter_upwards [ae_y_nonzero] with p hp
    have ha : 0 < |p.2| := abs_pos.mpr hp
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |p.2|)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hscale : (N : ℝ) ≤ scale n := by
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      unfold scale
      linarith
    have hz : 1 ≤ |scale n * p.2| := by
      rw [abs_mul, abs_of_nonneg (by linarith [scale_ge n])]
      exact (div_le_iff₀ ha).mp (hN.le.trans hscale)
    simp [narrowTest, vertical_zero hz]

lemma eta_sq_integral_pos : 0 < ∫ x : ℝ, eta x * eta x := by
  have hc : Continuous (fun x : ℝ => eta x * eta x) :=
    eta_smooth.continuous.mul eta_smooth.continuous
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero eta_compact.mul_right
      (fun x => mul_self_nonneg (eta x)) (x := (1 / 2 : ℝ)) ?_
  have hx : eta (1 / 2) = 1 :=
    horizontalBump.one_of_mem_closedBall (by norm_num [horizontalBump, Metric.mem_closedBall])
  change eta (1 / 2) * eta (1 / 2) ≠ 0
  rw [hx]
  norm_num

end SlitDiskAux

theorem OMA.solution : type_of% @OMA.S_mo_435305.main := by
  open OMA.S_mo_435305 SlitDiskAux in
  rintro ⟨E, C, _, hE⟩
  let w := E exampleFunction
  have he := (hE exampleFunction).1
  change w.value =ᵐ[volume.restrict slitDisk] step eta at he
  have he' : ∀ᵐ p ∂(volume : Measure Plane), p ∈ slitDisk → w.value p = step eta p :=
    (ae_restrict_iff' slit_measurable).mp he
  have hig : Integrable w.dy := by simpa using w.dy_integrable
  have ht := narrow_integral_vanish hig
  have hconstant (n : ℕ) :
      (∫ p : Plane, w.dy p * narrowTest n p) = ∫ x : ℝ, eta x * eta x := by
    have hweak := w.weak_y (narrowTest n) (narrow_smooth n) (narrow_compact n) (subset_univ _)
    simp only [setIntegral_univ] at hweak
    have htransfer :
        (∫ p : Plane, w.value p * directionalDerivative (0, 1) (narrowTest n) p) =
          ∫ p : Plane, step eta p * directionalDerivative (0, 1) (narrowTest n) p := by
      apply integral_congr_ae
      filter_upwards [he', ae_y_nonzero] with p hp hp'
      by_cases hd : p ∈ disk
      · rw [hp ⟨hd, fun h => hp' h.2⟩]
      · rw [partial_zero_outside (narrow_inside_disk n) hd, mul_zero, mul_zero]
    rw [htransfer, step_partial_y_integral (narrow_smooth n) (narrow_compact n)] at hweak
    have hf (x : ℝ) : narrowTest n (x, 0) = eta x := by
      simp [narrowTest, vertical_at_zero]
    simp_rw [hf] at hweak
    linarith
  have ht' := ht.congr (fun n => hconstant n)
  have hzero : (∫ x : ℝ, eta x * eta x) = 0 := tendsto_nhds_unique tendsto_const_nhds ht'
  linarith [eta_sq_integral_pos]
