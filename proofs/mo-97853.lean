import OMAStatements.S_mo_97853

/-!
Proof of the varifold counterexample in mo-97853.
The ambient plane is `ℂ` with its Euclidean metric. The two closed unit disks
have centers `-1` and `1`. The interval integrals below are the first variation
calculations in their unit-speed circle parameters.
-/

namespace OMA.TangentDisks97853

open Set Metric MeasureTheory OMA.S_mo_97853
open scoped ENNReal

noncomputable def region : Set ℂ := closedBall (-1 : ℂ) 1 ∪ closedBall (1 : ℂ) 1

theorem region_compact : IsCompact region :=
  IsCompact.union (isCompact_closedBall _ _) (isCompact_closedBall _ _)

theorem region_starConvex : StarConvex ℝ (0 : ℂ) region := by
  apply StarConvex.union
  · exact (convex_closedBall _ _).starConvex (by norm_num [dist_eq_norm])
  · exact (convex_closedBall _ _).starConvex (by norm_num [dist_eq_norm])

theorem region_simplyConnected : SimplyConnectedSpace region :=
  @SimplyConnectedSpace.ofContractible region _
    (region_starConvex.contractibleSpace ⟨0, Or.inl (by norm_num [dist_eq_norm])⟩)

private theorem sq_dist_real_center (z : ℂ) (c : ℝ) :
    dist z (c : ℂ) ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

theorem spheres_contact : sphere (-1 : ℂ) 1 ∩ sphere (1 : ℂ) 1 = {0} := by
  ext z
  rw [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hl, hr⟩
    rw [mem_sphere] at hl hr
    have hl' := sq_dist_real_center z (-1)
    have hr' := sq_dist_real_center z 1
    push_cast at hl' hr'
    rw [hl] at hl'
    rw [hr] at hr'
    have hRe : z.re = 0 := by nlinarith only [hl', hr']
    have hIm : z.im = 0 := by
      rw [hRe] at hr'
      nlinarith only [hr']
    exact Complex.ext (by simpa using hRe) (by simpa using hIm)
  · rintro rfl
    constructor <;> norm_num [mem_sphere, dist_eq_norm]

private theorem sq_dist_vertical (z : ℂ) (a c : ℝ) :
    dist (z + (a : ℂ) * Complex.I) (c : ℂ) ^ 2 =
      dist z (c : ℂ) ^ 2 + 2 * z.im * a + a ^ 2 := by
  rw [sq_dist_real_center, sq_dist_real_center]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem not_interior_of_dist (z : ℂ)
    (hl : 1 ≤ dist z (-1 : ℂ)) (hr : 1 ≤ dist z (1 : ℂ)) :
    z ∉ interior region := by
  intro h
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h) with ⟨ε, hε, hsub⟩
  let a : ℝ := if 0 ≤ z.im then ε/2 else -(ε/2)
  have ha : 0 < a ^ 2 := by
    apply sq_pos_of_ne_zero
    dsimp [a]
    split <;> linarith
  have habs : |a| = ε/2 := by
    dsimp [a]
    split <;> simp [abs_of_pos (show 0 < ε / 2 by positivity)]
  have ha' : 0 ≤ z.im * a := by
    dsimp [a]
    split_ifs with h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (by linarith)
  have hnear : z + (a : ℂ) * Complex.I ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
    simp [habs, show ε/2 < ε by linarith]
  have haway (c : ℝ) (hc : 1 ≤ dist z (c : ℂ)) :
      ¬ z + (a : ℂ) * Complex.I ∈ closedBall (c : ℂ) 1 := by
    rw [mem_closedBall]
    intro hd
    have hsq := sq_dist_vertical z a c
    nlinarith only [hsq, ha, ha', hc, hd,
      dist_nonneg (x := z + (a : ℂ) * Complex.I) (y := (c : ℂ)),
      sq_nonneg (dist z (c : ℂ) - 1)]
  rcases hsub hnear with hleft | hright
  · exact haway (-1) (by simpa using hl) (by simpa using hleft)
  · exact haway 1 (by simpa using hr) (by simpa using hright)

theorem actual_boundary : frontier region = sphere (-1 : ℂ) 1 ∪ sphere (1 : ℂ) 1 := by
  apply Set.Subset.antisymm
  · intro z hz
    change z ∈ closure region \ interior region at hz
    rw [region_compact.isClosed.closure_eq] at hz
    rcases hz.1 with h | h
    · left
      rw [mem_sphere]
      apply le_antisymm (mem_closedBall.mp h)
      by_contra! hd
      have hball : z ∈ interior (ball (-1 : ℂ) 1) := by
        rwa [isOpen_ball.interior_eq, mem_ball]
      exact hz.2 (interior_mono (ball_subset_closedBall.trans subset_union_left) hball)
    · right
      rw [mem_sphere]
      apply le_antisymm (mem_closedBall.mp h)
      by_contra! hd
      have hball : z ∈ interior (ball (1 : ℂ) 1) := by
        rwa [isOpen_ball.interior_eq, mem_ball]
      exact hz.2 (interior_mono (ball_subset_closedBall.trans subset_union_right) hball)
  · intro z hz
    change z ∈ closure region \ interior region
    refine ⟨?_, ?_⟩
    · exact subset_closure (hz.imp (fun h ↦ sphere_subset_closedBall h)
        (fun h ↦ sphere_subset_closedBall h))
    · have hL := sq_dist_real_center z (-1)
      have hR := sq_dist_real_center z 1
      push_cast at hL hR
      rcases hz with h | h
      · rw [mem_sphere] at h
        apply not_interior_of_dist z (le_of_eq h.symm)
        by_contra! hd
        rw [h] at hL
        have hd' := (sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 hd
        nlinarith only [hL, hR, hd', sq_nonneg z.re, sq_nonneg z.im]
      · rw [mem_sphere] at h
        refine not_interior_of_dist z ?_ (le_of_eq h.symm)
        by_contra! hd
        rw [h] at hR
        have hd' := (sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 hd
        nlinarith only [hL, hR, hd', sq_nonneg z.re, sq_nonneg z.im]

noncomputable def unitVelocity (t : ℝ) : ℂ := circleMap 0 1 t * Complex.I

theorem unitVelocity_norm (t : ℝ) : ‖unitVelocity t‖ = 1 := by
  simp [unitVelocity]

theorem circle_unit_deriv (c : ℂ) (t : ℝ) : HasDerivAt (circleMap c 1) (unitVelocity t) t :=
  hasDerivAt_circleMap c 1 t

theorem circle_acceleration (t : ℝ) : HasDerivAt unitVelocity (-circleMap 0 1 t) t := by
  have h := (circle_unit_deriv 0 t).mul_const Complex.I
  have heq : unitVelocity t * Complex.I = -circleMap 0 1 t := by
    unfold unitVelocity
    rw [mul_assoc, Complex.I_mul_I, mul_neg, mul_one]
  rw [heq] at h
  exact h

theorem planeDot_eq_inner (z w : ℂ) : planeDot z w = inner ℝ z w := by
  rw [Complex.inner]
  simp [planeDot, Complex.mul_re] <;> ring

private theorem product_deriv {f g : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun x ↦ planeDot (f x) (g x))
      (planeDot a (g t) + planeDot (f t) b) t := by
  have hfRe : HasDerivAt (fun x ↦ (f x).re) a.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hfIm : HasDerivAt (fun x ↦ (f x).im) a.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hgRe : HasDerivAt (fun x ↦ (g x).re) b.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hgIm : HasDerivAt (fun x ↦ (g x).im) b.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  convert ((hfRe.mul hgRe).add (hfIm.mul hgIm)) using 1 <;> first | rfl | (unfold planeDot; ring)

noncomputable def tangentialDiv (c : ℂ) (X : ℂ → ℂ) (t : ℝ) : ℝ :=
  planeDot (fderiv ℝ X (circleMap c 1 t) (unitVelocity t)) (unitVelocity t)

noncomputable def curvatureTerm (c : ℂ) (X : ℂ → ℂ) (t : ℝ) : ℝ :=
  planeDot (X (circleMap c 1 t)) (circleMap 0 1 t)

theorem circle_first_variation (c : ℂ) (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), tangentialDiv c X t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), curvatureTerm c X t := by
  let F := fun t ↦ planeDot (X (circleMap c 1 t)) (unitVelocity t)
  have hF (t : ℝ) : HasDerivAt F (tangentialDiv c X t - curvatureTerm c X t) t := by
    have hComp := (hX.differentiable (by decide) (circleMap c 1 t)).hasFDerivAt.comp_hasDerivAt t
      (circle_unit_deriv c t)
    convert product_deriv hComp (circle_acceleration t) using 1
    · rfl
    · simp [tangentialDiv, curvatureTerm, planeDot]
      ring
  have hTD : Continuous (tangentialDiv c X) := by
    unfold tangentialDiv planeDot unitVelocity
    have := hX.continuous_fderiv (by decide)
    fun_prop
  have hCT : Continuous (curvatureTerm c X) := by
    unfold curvatureTerm planeDot
    have := hX.continuous
    fun_prop
  have h₀ : F (2 * Real.pi) = F 0 := by
    simp [F, unitVelocity, circleMap, Complex.exp_two_pi_mul_I]
  have hw := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc 0 (2 * Real.pi)) ↦ hF t) ((hTD.sub hCT).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hTD.intervalIntegrable ..) (hCT.intervalIntegrable ..), h₀,
    sub_self] at hw
  exact sub_eq_zero.mp hw

theorem circle_lipschitz (c : ℂ) : LipschitzWith 1 (circleMap c 1) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (circle_unit_deriv c t).differentiableAt)
  intro t
  rw [(circle_unit_deriv c t).deriv]
  exact_mod_cast (unitVelocity_norm t).le

noncomputable local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

private noncomputable def circleLength : Measure Circle := Measure.hausdorffMeasure 1

private theorem sphere_finite (c : ℂ) : (Measure.hausdorffMeasure 1) (sphere c 1) < ⊤ := by
  have h := (circle_lipschitz c).hausdorffMeasure_image_le (d := 1) (by norm_num)
    (Ioc 0 (2 * Real.pi))
  rw [image_circleMap_Ioc] at h
  have hb : (Measure.hausdorffMeasure 1) (sphere c 1) ≤ ENNReal.ofReal (2 * Real.pi) := by
    simpa [Real.volume_Ioc] using h
  exact hb.trans_lt ENNReal.ofReal_lt_top

local instance circleLength_finite : IsFiniteMeasure circleLength := by
  constructor
  have hi : Isometry (fun x : Circle ↦ (x : ℂ)) := by
    apply Isometry.of_dist_eq
    intro u v
    rfl
  have h := hi.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) univ
  change (Measure.hausdorffMeasure 1) ((fun x : Circle ↦ (x : ℂ)) '' univ) = circleLength univ at h
  have hset : (fun x : Circle ↦ (x : ℂ)) '' univ = sphere 0 1 := by
    ext z
    simp [Circle]
  rw [hset] at h
  rw [← h]
  exact sphere_finite 0

private theorem circleLength_rotate (u : Circle) :
    Measure.map (fun v : Circle ↦ u * v) circleLength = circleLength := by
  have hI : Isometry (fun v : Circle ↦ u * v) := by
    apply Isometry.of_dist_eq
    intro v w
    change dist ((u : ℂ) * (v : ℂ)) ((u : ℂ) * (w : ℂ)) = dist (v : ℂ) (w : ℂ)
    rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, dist_eq_norm]
  have hS : Function.Surjective (fun v : Circle ↦ u * v) := fun v ↦ ⟨u⁻¹ * v, by simp⟩
  rw [circleLength, hI.map_hausdorffMeasure (Or.inl (by norm_num)), hS.range_eq,
    Measure.restrict_univ]

private abbrev Angles := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private noncomputable def angleChart : Angles ≃ₜ Circle := AddCircle.homeomorphCircle'

private theorem angleChart_add (x y : Angles) : angleChart (x + y) = angleChart x * angleChart y := by
  exact Real.Angle.toCircle_add x y

private noncomputable def angleLength : Measure Angles := Measure.map angleChart.symm circleLength

local instance angleLength_finite : IsFiniteMeasure angleLength := by
  unfold angleLength
  infer_instance

local instance angleLength_invariant : angleLength.IsAddLeftInvariant := by
  constructor
  intro a
  change Measure.map (a + ·) (Measure.map angleChart.symm circleLength) = _
  rw [Measure.map_map (by fun_prop) angleChart.symm.continuous.measurable]
  have h : (a + ·) ∘ angleChart.symm = angleChart.symm ∘ (angleChart a * ·) := by
    funext x
    apply angleChart.injective
    simp [angleChart_add]
  rw [h, ← Measure.map_map angleChart.symm.continuous.measurable (by fun_prop), circleLength_rotate]
  rfl

private theorem circleLength_integral (f : Circle → ℝ) (hf : Continuous f) :
    (∫ u, f u ∂circleLength) = (angleLength.addHaarScalarFactor volume : ℝ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (Circle.exp t) := by
  have hu := Measure.isAddLeftInvariant_eq_smul angleLength (volume : Measure Angles)
  have hmap : Measure.map angleChart angleLength = circleLength := by
    unfold angleLength
    rw [Measure.map_map angleChart.continuous.measurable angleChart.symm.continuous.measurable]
    simp [Function.comp_def]
  rw [← hmap, integral_map angleChart.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  conv_lhs => rw [hu]
  change (∫ x, f (angleChart x)
    ∂((↑(angleLength.addHaarScalarFactor volume) : ℝ≥0∞) • (volume : Measure Angles))) = _
  rw [integral_smul_measure]
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (f ∘ angleChart)
  have hmk (t : ℝ) : angleChart (t : Angles) = Circle.exp t :=
    AddCircle.homeomorphCircle'_apply_mk t
  have he : (∫ x : Angles, f (angleChart x)) = ∫ t in (0 : ℝ)..(2 * Real.pi), f (Circle.exp t) := by
    simpa only [Function.comp_apply, zero_add, hmk] using hp.symm
  rw [he]
  simp [smul_eq_mul]

private def translatedCircle (c : ℂ) (u : Circle) : ℂ := c + (u : ℂ)

private theorem translatedCircle_isometry (c : ℂ) : Isometry (translatedCircle c) := by
  apply Isometry.of_dist_eq
  intro u v
  change dist (c + (u : ℂ)) (c + (v : ℂ)) = dist (u : ℂ) (v : ℂ)
  exact dist_add_left _ _ _

private theorem translatedCircle_range (c : ℂ) : range (translatedCircle c) = sphere c 1 := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    rw [mem_sphere, dist_eq_norm, translatedCircle, add_sub_cancel_left (c : ℂ) (u : ℂ)]
    exact Circle.norm_coe u
  · intro hz
    have hz' : z - c ∈ sphere (0 : ℂ) 1 := by
      simpa [mem_sphere, dist_eq_norm] using hz
    refine ⟨⟨z - c, hz'⟩, ?_⟩
    simp [translatedCircle]

private theorem translatedCircle_map (c : ℂ) :
    Measure.map (translatedCircle c) circleLength = hausdorffLength.restrict (sphere c 1) := by
  unfold circleLength hausdorffLength
  rw [(translatedCircle_isometry c).map_hausdorffMeasure (Or.inl (by norm_num)), translatedCircle_range]

private theorem circleMap_offset (c : ℂ) (t : ℝ) : circleMap c 1 t - c = circleMap 0 1 t := by
  simp [circleMap]

theorem circle_hausdorff_first_variation (c : ℂ) (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) :
    (∫ z in sphere c 1,
          planeDot (fderiv ℝ X z ((z - c) * Complex.I)) ((z - c) * Complex.I) ∂hausdorffLength) =
      ∫ z in sphere c 1, planeDot (X z) (z - c) ∂hausdorffLength := by
  let F := fun z : ℂ ↦ planeDot (fderiv ℝ X z ((z - c) * Complex.I)) ((z - c) * Complex.I)
  let G := fun z : ℂ ↦ planeDot (X z) (z - c)
  change ∫ z, F z ∂(hausdorffLength.restrict (sphere c 1)) =
    ∫ z, G z ∂(hausdorffLength.restrict (sphere c 1))
  have hF : Continuous F := by
    unfold F planeDot
    have := hX.continuous_fderiv (by decide)
    fun_prop
  have hG : Continuous G := by
    unfold G planeDot
    have := hX.continuous
    fun_prop
  have hcont := (translatedCircle_isometry c).continuous
  rw [← translatedCircle_map,
    integral_map hcont.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_map hcont.measurable.aemeasurable hG.aestronglyMeasurable]
  change (∫ u, (F ∘ translatedCircle c) u ∂circleLength) =
    ∫ u, (G ∘ translatedCircle c) u ∂circleLength
  rw [circleLength_integral (F ∘ translatedCircle c) (hF.comp hcont),
    circleLength_integral (G ∘ translatedCircle c) (hG.comp hcont)]
  apply congrArg (fun x : ℝ ↦ (angleLength.addHaarScalarFactor volume : ℝ) * x)
  have hmap (t : ℝ) : translatedCircle c (Circle.exp t) = circleMap c 1 t := by
    simp [translatedCircle, circleMap]
  have heF : (fun t ↦ F (translatedCircle c (Circle.exp t))) = tangentialDiv c X := by
    funext t
    simp [F, tangentialDiv, hmap, unitVelocity]
  have heG : (fun t ↦ G (translatedCircle c (Circle.exp t))) = curvatureTerm c X := by
    funext t
    simp [G, curvatureTerm, hmap]
  change (∫ t in (0 : ℝ)..(2 * Real.pi), F (translatedCircle c (Circle.exp t))) =
    ∫ t in (0 : ℝ)..(2 * Real.pi), G (translatedCircle c (Circle.exp t))
  rw [heF, heG]
  exact circle_first_variation c X hX

private theorem reLipschitz : LipschitzWith 1 Complex.re := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm, Real.norm_eq_abs, Complex.sub_re] using Complex.abs_re_le_norm (x - y)

private theorem semicircle_point (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (sgn : Bool) :
    Complex.mk x (if sgn then Real.sqrt (1-x^2) else -Real.sqrt (1-x^2)) ∈ sphere 0 1 := by
  have hsq : 0 ≤ 1 - x ^ 2 := by
    have h₁ := hx.1
    have h₂ := hx.2
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)]
  let y := if sgn then Real.sqrt (1-x^2) else -Real.sqrt (1-x^2)
  have hy : y ^ 2 = 1 - x ^ 2 := by
    dsimp [y]
    split <;> simp [Real.sq_sqrt hsq]
  change dist (Complex.mk x y) 0 = 1
  have hn := sq_dist_real_center (Complex.mk x y) 0
  push_cast at hn
  change dist (Complex.mk x y) 0 ^ 2 = (x - 0) ^ 2 + y ^ 2 at hn
  nlinarith only [hn, hy, dist_nonneg (x := Complex.mk x y) (y := (0 : ℂ))]

private theorem unit_sphere_lower : (4 : ℝ≥0∞) ≤ hausdorffLength (sphere 0 1) := by
  let U : Set ℂ := sphere 0 1 ∩ {z | 0 ≤ z.im}
  let L : Set ℂ := sphere 0 1 ∩ {z | z.im < 0}
  have hU : Icc (-1 : ℝ) 1 ⊆ Complex.re '' U := by
    intro x hx
    exact ⟨Complex.mk x (Real.sqrt (1-x^2)),
      ⟨semicircle_point x hx true, Real.sqrt_nonneg _⟩, rfl⟩
  have hL : Ioo (-1 : ℝ) 1 ⊆ Complex.re '' L := by
    intro x hx
    have hs : 0 < 1 - x ^ 2 := by
      have h₁ := hx.1
      have h₂ := hx.2
      nlinarith [mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 + x by linarith)]
    exact ⟨Complex.mk x (-Real.sqrt (1-x^2)),
      ⟨semicircle_point x ⟨hx.1.le, hx.2.le⟩ false, neg_neg_of_pos (Real.sqrt_pos.2 hs)⟩, rfl⟩
  have hU' : (2 : ℝ≥0∞) ≤ hausdorffLength U := by
    have h := (reLipschitz.hausdorffMeasure_image_le (d := 1) (by norm_num) U)
    have hu := measure_mono (μ := Measure.hausdorffMeasure 1) hU
    have h' := hu.trans h
    norm_num [Real.volume_Icc] at h'
    exact h'
  have hL' : (2 : ℝ≥0∞) ≤ hausdorffLength L := by
    have h := (reLipschitz.hausdorffMeasure_image_le (d := 1) (by norm_num) L)
    have hl := measure_mono (μ := Measure.hausdorffMeasure 1) hL
    have h' := hl.trans h
    norm_num [Real.volume_Ioo] at h'
    exact h'
  have hSet : U ∪ L = sphere 0 1 := by
    ext z
    simp [U, L, ← and_or_left, le_or_gt 0 z.im]
  have hDis : Disjoint U L := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    exact (not_lt_of_ge (show 0 ≤ z.im from h₁.2)) (show z.im < 0 from h₂.2)
  have hMeas : MeasurableSet L :=
    isClosed_sphere.measurableSet.inter (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  rw [← hSet, measure_union hDis hMeas]
  calc
    (4 : ℝ≥0∞) = 2 + 2 := by norm_num
    _ ≤ hausdorffLength U + hausdorffLength L := add_le_add hU' hL'

private theorem sphere_length_invariant (c : ℂ) :
    hausdorffLength (sphere c 1) = circleLength univ := by
  have h := congrArg (fun ν : Measure ℂ ↦ ν univ) (translatedCircle_map c)
  rw [Measure.map_apply (translatedCircle_isometry c).continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  exact h.symm

theorem sphere_lower (c : ℂ) : (4 : ℝ≥0∞) ≤ hausdorffLength (sphere c 1) := by
  rw [sphere_length_invariant c, ← sphere_length_invariant 0]
  exact unit_sphere_lower

local instance : NullSingletonClass hausdorffLength :=
  Measure.nullSingletonClass_hausdorff ℂ (by norm_num : (0 : ℝ) < 1)

private theorem ae_not_contact : ∀ᵐ z ∂hausdorffLength, z ≠ (0 : ℂ) := by
  rw [ae_iff]
  simpa using (measure_singleton (μ := hausdorffLength) (0 : ℂ))

private theorem sphere_aeDisjoint : AEDisjoint hausdorffLength (sphere (-1 : ℂ) 1) (sphere (1 : ℂ) 1) := by
  change hausdorffLength (sphere (-1 : ℂ) 1 ∩ sphere (1 : ℂ) 1) = 0
  rw [spheres_contact, measure_singleton]

theorem boundaryLength_add : boundaryLength region =
    hausdorffLength.restrict (sphere (-1 : ℂ) 1) + hausdorffLength.restrict (sphere (1 : ℂ) 1) := by
  unfold boundaryLength
  rw [actual_boundary]
  exact Measure.restrict_union₀ sphere_aeDisjoint isClosed_sphere.measurableSet.nullMeasurableSet

theorem boundaryLength_finite : boundaryLength region univ < ⊤ := by
  rw [boundaryLength_add, Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact ENNReal.add_lt_top.2 ⟨sphere_finite (-1), sphere_finite 1⟩

theorem total_boundary_curvature : (2 * Real.pi) < ∫ _ : ℂ, (1 : ℝ) ∂boundaryLength region := by
  have hL := sphere_lower (-1)
  have hR := sphere_lower 1
  have ht : (8 : ℝ≥0∞) ≤ boundaryLength region univ := by
    rw [boundaryLength_add, Measure.add_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    calc
      (8 : ℝ≥0∞) = 4 + 4 := by norm_num
      _ ≤ _ := add_le_add hL hR
  have ht' := ENNReal.toReal_mono boundaryLength_finite.ne ht
  norm_num at ht'
  simp [measureReal_def]
  linarith [Real.pi_lt_four]

noncomputable def diskNormal : ℂ → ℂ := by
  classical
  exact (sphere (-1 : ℂ) 1).piecewise (fun z ↦ z - (-1 : ℂ)) (fun z ↦ z - (1 : ℂ))

theorem diskNormal_measurable : Measurable diskNormal := by
  unfold diskNormal
  exact Measurable.piecewise isClosed_sphere.measurableSet (by fun_prop) (by fun_prop)

private theorem normal_left (z : ℂ) (hz : z ∈ sphere (-1 : ℂ) 1) : diskNormal z = z - (-1 : ℂ) := by
  classical
  simp only [diskNormal, Set.piecewise, if_pos hz]

private theorem normal_right (z : ℂ) (hz : z ∈ sphere (1 : ℂ) 1) (hne : z ≠ 0) :
    diskNormal z = z - (1 : ℂ) := by
  have hn : z ∉ sphere (-1 : ℂ) 1 := by
    intro h
    have ht : z ∈ sphere (-1 : ℂ) 1 ∩ sphere (1 : ℂ) 1 := ⟨h, hz⟩
    rw [spheres_contact, mem_singleton_iff] at ht
    exact hne ht
  classical
  simp only [diskNormal, Set.piecewise, if_neg hn]

private theorem integrate_branches (f : ℂ → ℂ → ℝ)
    (hf : ∀ c, Continuous (fun z ↦ f z (z-c))) :
    (∫ z, f z (diskNormal z) ∂boundaryLength region) =
      (∫ z in sphere (-1 : ℂ) 1, f z (z-(-1 : ℂ)) ∂hausdorffLength) +
      (∫ z in sphere (1 : ℂ) 1, f z (z-(1 : ℂ)) ∂hausdorffLength) := by
  have hL : (fun z ↦ f z (z-(-1 : ℂ))) =ᵐ[hausdorffLength.restrict (sphere (-1 : ℂ) 1)]
      (fun z ↦ f z (diskNormal z)) := by
    filter_upwards [ae_restrict_mem (μ := hausdorffLength) (isClosed_sphere.measurableSet :
      MeasurableSet (sphere (-1 : ℂ) 1))] with z hz
    rw [normal_left z hz]
  have hR : (fun z ↦ f z (z-(1 : ℂ))) =ᵐ[hausdorffLength.restrict (sphere (1 : ℂ) 1)]
      (fun z ↦ f z (diskNormal z)) := by
    change ∀ᵐ z ∂hausdorffLength.restrict (sphere (1 : ℂ) 1), f z (z-1) = f z (diskNormal z)
    rw [ae_restrict_iff' isClosed_sphere.measurableSet]
    filter_upwards [ae_not_contact] with z hn hz
    rw [normal_right z hz hn]
  have hI (c : ℂ) : IntegrableOn (fun z ↦ f z (z-c)) (sphere c 1) hausdorffLength :=
    (hf c).continuousOn.integrableOn_of_subset_isCompact (isCompact_sphere _ _)
      isClosed_sphere.measurableSet Subset.rfl (sphere_finite c).ne
  rw [boundaryLength_add, integral_add_measure ((hI (-1)).congr hL) ((hI 1).congr hR),
    integral_congr_ae hL.symm, integral_congr_ae hR.symm]

theorem boundary_first_variation (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) :
    (∫ z, planeDot (fderiv ℝ X z (diskNormal z * Complex.I)) (diskNormal z * Complex.I)
      ∂boundaryLength region) = ∫ z, planeDot (X z) (diskNormal z) ∂boundaryLength region := by
  rw [integrate_branches (fun z n ↦ planeDot (fderiv ℝ X z (n * Complex.I)) (n * Complex.I)),
    integrate_branches (fun z n ↦ planeDot (X z) n)]
  · rw [circle_hausdorff_first_variation (-1) X hX, circle_hausdorff_first_variation 1 X hX]
  · intro c
    unfold planeDot
    have := hX.continuous
    fun_prop
  · intro c
    unfold planeDot
    have := hX.continuous_fderiv (by decide)
    fun_prop

private theorem disks_only_contact (z : ℂ) (hL : z ∈ closedBall (-1 : ℂ) 1)
    (hR : z ∈ closedBall (1 : ℂ) 1) : z = 0 := by
  have hl := sq_dist_real_center z (-1)
  have hr := sq_dist_real_center z 1
  push_cast at hl hr
  have hl' := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 (mem_closedBall.mp hL)
  have hr' := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 (mem_closedBall.mp hR)
  have hre : z.re = 0 := by nlinarith only [hl, hr, hl', hr', sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith only [hl, hr, hl', hr', sq_nonneg z.re]
  exact Complex.ext (by simpa using hre) (by simpa using him)

private theorem has_chart (c d : ℂ) (z : ℂ) (hz : z ∈ sphere c 1)
    (haway : z ∉ closedBall d 1) (hN : diskNormal z = z - c)
    (hregion : region = closedBall c 1 ∪ closedBall d 1)
    (hboundary : frontier region = sphere c 1 ∪ sphere d 1) :
    UnitDiskChartAt region (diskNormal z) z := by
  have hx : z ∈ range (circleMap c 1) := by simpa using hz
  rcases hx with ⟨t, ht⟩
  refine ⟨c, t, (closedBall d 1)ᶜ, isClosed_closedBall.isOpen_compl, haway,
    ?_, ?_, ht, hN, ?_⟩
  · rw [hregion]
    ext y
    constructor
    · rintro ⟨hy, hy' | hy'⟩
      · exact ⟨hy, hy'⟩
      · exact (hy hy').elim
    · exact fun h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [hboundary]
    ext y
    constructor
    · rintro ⟨hy, hy' | hy'⟩
      · exact ⟨hy, hy'⟩
      · exact (hy (sphere_subset_closedBall hy')).elim
    · exact fun h ↦ ⟨h.1, Or.inl h.2⟩
  · rw [hN, ← ht, circleMap_offset]
    exact circle_unit_deriv c t

theorem boundary_ae_chart : ∀ᵐ z ∂boundaryLength region, UnitDiskChartAt region (diskNormal z) z := by
  rw [boundaryLength_add, ae_add_measure_iff]
  constructor
  · rw [ae_restrict_iff' isClosed_sphere.measurableSet]
    filter_upwards [ae_not_contact] with z hz hl
    exact has_chart (-1) 1 z hl (fun hr ↦ hz (disks_only_contact z (sphere_subset_closedBall hl) hr))
      (normal_left z hl) rfl actual_boundary
  · rw [ae_restrict_iff' isClosed_sphere.measurableSet]
    filter_upwards [ae_not_contact] with z hz hr
    exact has_chart 1 (-1) z hr (fun hl ↦ hz (disks_only_contact z hl (sphere_subset_closedBall hr)))
      (normal_right z hr hz) (by rw [region, union_comm]) (by rw [actual_boundary, union_comm])

theorem interior_nonempty : (interior region).Nonempty := by
  refine ⟨-1, interior_mono (ball_subset_closedBall.trans subset_union_left) ?_⟩
  rw [isOpen_ball.interior_eq]
  exact mem_ball_self (by norm_num)

theorem boundary_parametrizations : ∃ f g : ℝ → ℂ, LipschitzWith 1 f ∧ LipschitzWith 1 g ∧
    frontier region = range f ∪ range g := by
  refine ⟨circleMap (-1) 1, circleMap 1 1, circle_lipschitz (-1), circle_lipschitz 1, ?_⟩
  simpa using actual_boundary

theorem curvature_essentially_bounded : MemLp (fun _ : ℂ ↦ (1 : ℝ)) ⊤ (boundaryLength region) := by
  letI : IsFiniteMeasure (boundaryLength region) := ⟨boundaryLength_finite⟩
  exact memLp_const 1

end OMA.TangentDisks97853

open OMA.TangentDisks97853

theorem OMA.solution : type_of% @OMA.S_mo_97853.main := by
  refine ⟨region, diskNormal, fun _ => 1, region_compact, region_simplyConnected,
    interior_nonempty, boundary_parametrizations, boundaryLength_finite,
    diskNormal_measurable, boundary_ae_chart, curvature_essentially_bounded,
    ?_, total_boundary_curvature⟩
  intro X hX
  simpa only [one_mul] using boundary_first_variation X hX
