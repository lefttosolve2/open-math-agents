import OMAStatements.S_mo_84406


/-!
First variation of the weighted radial length in MO 84406.
The profile slope may be merely measurable. The perturbation and its slope
are continuous on the compact interval on which the variation is applied.
-/

namespace WeightedRadialVariation

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

noncomputable def radialNorm (u v : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + v ^ 2)

noncomputable def perturbed (w y d v e : ℝ → ℝ) (s x : ℝ) : ℝ :=
  w x * radialNorm (y x + s * v x) (d x + s * e x)

noncomputable def variation (w y d v e : ℝ → ℝ) (s x : ℝ) : ℝ :=
  w x * (((y x + s * v x) * v x + (d x + s * e x) * e x) /
    radialNorm (y x + s * v x) (d x + s * e x))

theorem radialNorm_pos {u v : ℝ} (hu : 0 < u) : 0 < radialNorm u v := by
  unfold radialNorm
  exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hu 2) (sq_nonneg v))

theorem perturbed_derivative (w y d v e : ℝ → ℝ) {s x : ℝ} (h : 0 < y x + s * v x) :
    HasDerivAt (fun z => perturbed w y d v e z x) (variation w y d v e s x) s := by
  have hY : HasDerivAt (fun z => y x + z * v x) (v x) s := by
    exact (((hasDerivAt_id s).mul_const (v x)).const_add (y x)).congr_deriv (one_mul _)
  have hD : HasDerivAt (fun z => d x + z * e x) (e x) s := by
    exact (((hasDerivAt_id s).mul_const (e x)).const_add (d x)).congr_deriv (one_mul _)
  have hR : 0 < (y x + s * v x) ^ 2 + (d x + s * e x) ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg _)
  have hN := ((hY.pow 2).add (hD.pow 2)).sqrt hR.ne'
  apply (hN.const_mul (w x)).congr_deriv
  have hS : Real.sqrt ((y x + s * v x) ^ 2 + (d x + s * e x) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 hR).ne'
  simp only [variation, radialNorm, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp [hS]

theorem abs_le_radialNorm_left (u v : ℝ) : |u| ≤ radialNorm u v := by
  unfold radialNorm
  rw [← Real.sqrt_sq_eq_abs u]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_le_radialNorm_right (u v : ℝ) : |v| ≤ radialNorm u v := by
  have h : radialNorm u v = radialNorm v u := by unfold radialNorm; rw [add_comm]
  rw [h]
  exact abs_le_radialNorm_left v u

theorem variation_bound (w y d v e : ℝ → ℝ) {s x : ℝ} (h : 0 < y x + s * v x) :
    ‖variation w y d v e s x‖ ≤ |w x| * (|v x| + |e x|) := by
  let u := y x + s * v x
  let z := d x + s * e x
  have hn : 0 < radialNorm u z := radialNorm_pos h
  have hprod :
      |u * v x + z * e x| ≤ radialNorm u z * (|v x| + |e x|) := by
    calc
      _ ≤ |u * v x| + |z * e x| := abs_add_le _ _
      _ = |u| * |v x| + |z| * |e x| := by rw [abs_mul, abs_mul]
      _ ≤ radialNorm u z * |v x| + radialNorm u z * |e x| :=
        add_le_add (mul_le_mul_of_nonneg_right (abs_le_radialNorm_left u z) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_le_radialNorm_right u z) (abs_nonneg _))
      _ = _ := by ring
  change ‖w x * ((u * v x + z * e x) / radialNorm u z)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (div_le_iff₀ hn).2 (by simpa only [mul_comm] using hprod)

theorem perturbed_derivative_or_zero (w y d v e : ℝ → ℝ) {s x : ℝ}
    (h : 0 < y x + s * v x ∨ v x = 0 ∧ e x = 0) :
    HasDerivAt (fun z => perturbed w y d v e z x) (variation w y d v e s x) s := by
  rcases h with hp | ⟨hv, he⟩
  · exact perturbed_derivative w y d v e hp
  · simpa [perturbed, variation, hv, he] using hasDerivAt_const s (w x * radialNorm (y x) (d x))

theorem variation_bound_or_zero (w y d v e : ℝ → ℝ) {s x : ℝ}
    (h : 0 < y x + s * v x ∨ v x = 0 ∧ e x = 0) :
    ‖variation w y d v e s x‖ ≤ |w x| * (|v x| + |e x|) := by
  rcases h with hp | ⟨hv, he⟩
  · exact variation_bound w y d v e hp
  · simp [variation, hv, he]

theorem area_first_variation_of_supported {a b : ℝ} {w y d v e : ℝ → ℝ}
    {N : Set ℝ} (hN : N ∈ 𝓝 (0 : ℝ))
    (hw : AEMeasurable w (volume.restrict (Ι a b)))
    (hy : AEMeasurable y (volume.restrict (Ι a b)))
    (hd : AEMeasurable d (volume.restrict (Ι a b)))
    (hv : AEMeasurable v (volume.restrict (Ι a b)))
    (he : AEMeasurable e (volume.restrict (Ι a b)))
    (hpos : ∀ s ∈ N, ∀ x ∈ Ι a b, 0 < y x + s * v x ∨ v x = 0 ∧ e x = 0)
    (hbound : IntervalIntegrable (fun x => |w x| * (|v x| + |e x|)) volume a b)
    (hint : IntervalIntegrable (perturbed w y d v e 0) volume a b) :
    HasDerivAt
      (fun s => ∫ x in a..b, perturbed w y d v e s x)
      (∫ x in a..b, variation w y d v e 0 x) 0 := by
  have hY (t : ℝ) : AEMeasurable (fun x => y x + t * v x) (volume.restrict (Ι a b)) :=
    hy.add (aemeasurable_const.mul hv)
  have hD (t : ℝ) : AEMeasurable (fun x => d x + t * e x) (volume.restrict (Ι a b)) :=
    hd.add (aemeasurable_const.mul he)
  have hR (t : ℝ) : AEMeasurable
      (fun x => radialNorm (y x + t * v x) (d x + t * e x)) (volume.restrict (Ι a b)) :=
    ((hY t).pow_const 2 |>.add ((hD t).pow_const 2)).sqrt
  have hF (t : ℝ) : AEStronglyMeasurable (perturbed w y d v e t) (volume.restrict (Ι a b)) :=
    (hw.mul (hR t)).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (variation w y d v e 0) (volume.restrict (Ι a b)) :=
    (hw.mul ((((hY 0).mul hv).add ((hD 0).mul he)).div (hR 0))).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hN (Eventually.of_forall hF) hint hF'
    (Eventually.of_forall (fun x hx t ht => variation_bound_or_zero w y d v e (hpos t ht x hx))) hbound
    (Eventually.of_forall (fun x hx t ht => perturbed_derivative_or_zero w y d v e (hpos t ht x hx)))).2

theorem area_first_variation {a b : ℝ} {w y d v e : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (hd : AEMeasurable d (volume.restrict (Ι a b)))
    (hv : ContinuousOn v (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hypos : ∀ x ∈ Icc a b, 0 < y x) (hbv : ∀ x ∈ Icc a b, |v x| ≤ 1)
    (hint : IntervalIntegrable (perturbed w y d v e 0) volume a b) :
    HasDerivAt
      (fun s => ∫ x in a..b, perturbed w y d v e s x)
      (∫ x in a..b, variation w y d v e 0 x) 0 := by
  obtain ⟨x₀, hx₀, hx_min⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a b).Nonempty from ⟨a, le_rfl, hab⟩) hy
  let m := y x₀
  have hm : 0 < m := hypos x₀ hx₀
  have hmin (x : ℝ) (hx : x ∈ Icc a b) : m ≤ y x := hx_min hx
  let s := Metric.ball (0 : ℝ) (m / 2)
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  have hpos (t : ℝ) (ht : t ∈ s) (x : ℝ) (hx : x ∈ Ι a b) : 0 < y x + t * v x := by
    have hcc : x ∈ Icc a b := by rw [uIoc_of_le hab] at hx; exact Ioc_subset_Icc_self hx
    have hparam : |t| < m / 2 := by simpa [s, Metric.mem_ball, Real.dist_eq] using ht
    have hlow : -(m / 2) < t * v x := by
      have h := mul_le_mul_of_nonneg_left (hbv x hcc) (abs_nonneg t)
      simp only [mul_one] at h
      have hh : |t * v x| < m / 2 := by rw [abs_mul]; exact h.trans_lt hparam
      linarith [neg_abs_le (t * v x)]
    linarith [hmin x hcc]
  have hsub : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hwm := (hw.mono hsub).aemeasurable measurableSet_uIoc (μ := volume)
  have hym := (hy.mono hsub).aemeasurable measurableSet_uIoc (μ := volume)
  have hvm := (hv.mono hsub).aemeasurable measurableSet_uIoc (μ := volume)
  have hem := (he.mono hsub).aemeasurable measurableSet_uIoc (μ := volume)
  have hbound : IntervalIntegrable (fun x => |w x| * (|v x| + |e x|)) volume a b :=
    (hw.abs.mul (hv.abs.add he.abs)).intervalIntegrable_of_Icc hab
  exact area_first_variation_of_supported hs hwm hym hd hvm hem
    (fun t ht x hx => Or.inl (hpos t ht x hx)) hbound hint

end WeightedRadialVariation


namespace WeightedRadialVariation

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

noncomputable def weightedArea (w y : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * radialNorm (y x) (deriv y x)

def Admissible (w : ℝ → ℝ) (B : ℝ) (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 B ∧ y 0 = 1 ∧ IntervalIntegrable (weightedArea w y) volume 0 B

noncomputable def objective (w : ℝ → ℝ) (B : ℝ) (y : ℝ → ℝ) : ℝ :=
  (∫ x in 0..B, weightedArea w y x) + B * (y B - y 0) + B

theorem objective_eq_integral {w y : ℝ → ℝ} {B : ℝ} (hy : Admissible w B y) :
    objective w B y = ∫ x in 0..B, weightedArea w y x + B * deriv y x + 1 := by
  have hd := hy.1.intervalIntegrable_deriv.const_mul B
  rw [intervalIntegral.integral_add (hy.2.2.add hd) intervalIntegrable_const,
    intervalIntegral.integral_add hy.2.2 hd, intervalIntegral.integral_const_mul,
    hy.1.integral_deriv_eq_sub]
  simp [objective]

theorem radialNorm_add_le (u z v e : ℝ) :
    radialNorm (u + v) (z + e) ≤ radialNorm u z + (|v| + |e|) := by
  let pair (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hnorm (a b : ℝ) : ‖pair a b‖ = radialNorm a b := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pair, radialNorm, Real.norm_eq_abs, sq_abs]
  have hpair : pair (u + v) (z + e) = pair u z + pair v e := by
    ext i
    fin_cases i <;> rfl
  have hnorm' : radialNorm v e ≤ |v| + |e| := by
    unfold radialNorm
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg v) (abs_nonneg e)]
  calc
    _ = ‖pair (u + v) (z + e)‖ := (hnorm _ _).symm
    _ ≤ ‖pair u z‖ + ‖pair v e‖ := hpair ▸ norm_add_le _ _
    _ ≤ _ := by rw [hnorm, hnorm]; exact add_le_add_right hnorm' _

theorem supported_bound_integrable {w g : ℝ → ℝ} {B : ℝ}
    (hw : ContinuousOn w (Ioo 0 B)) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
    (hgS : tsupport g ⊆ Ioo 0 B) :
    Integrable (fun x => |w x| * (|g x| + |deriv g x|)) := by
  let f (x : ℝ) := |w x| * (|g x| + |deriv g x|)
  have hs : Function.support f ⊆ tsupport g := by
    intro x h
    by_contra hn
    exact h (by simp [f, image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn])
  have hc : ContinuousOn f (tsupport g) :=
    (hw.mono hgS).abs.mul ((hg.continuous.abs.add (hg.continuous_deriv (by simp)).abs).continuousOn)
  exact (integrableOn_iff_integrable_of_support_subset hs).1 (hc.integrableOn_compact hgK.isCompact)

theorem near_zero_supported_positive {B : ℝ} {y g : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 B)) (hg : Continuous g) (hgK : HasCompactSupport g)
    (hgS : tsupport g ⊆ Ioo 0 B) (hpos : ∀ x ∈ tsupport g, 0 < y x) :
    ∃ N : Set ℝ, N ∈ 𝓝 (0 : ℝ) ∧
      ∀ s ∈ N, ∀ x : ℝ, 0 < y x + s * g x ∨ g x = 0 ∧ deriv g x = 0 := by
  by_cases hn : (tsupport g).Nonempty
  · obtain ⟨a, ha, hmin⟩ := hgK.isCompact.exists_isMinOn hn
      (hy.mono (hgS.trans Ioo_subset_Icc_self))
    obtain ⟨b, hb, hmax⟩ := hgK.isCompact.exists_isMaxOn hn hg.abs.continuousOn
    let M := |g b| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let δ := y a / (2 * M)
    have hδ : 0 < δ := div_pos (hpos a ha) (by positivity)
    refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds _ hδ, ?_⟩
    intro s hN x
    by_cases hx : x ∈ tsupport g
    · left
      have hsm : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hN
      have hgm : |g x| ≤ M := (hmax hx).trans (by dsimp [M]; linarith)
      have hmul : |s * g x| < y a / 2 := by
        rw [abs_mul]
        calc
          _ ≤ |s| * M := mul_le_mul_of_nonneg_left hgm (abs_nonneg _)
          _ < δ * M := mul_lt_mul_of_pos_right hsm hM
          _ = _ := by dsimp [δ]; field_simp
      have hya : y a ≤ y x := hmin hx
      have hs' : -(y a / 2) < s * g x := (neg_lt_neg hmul).trans_le (neg_abs_le _)
      linarith [hpos a ha]
    · exact Or.inr ⟨image_eq_zero_of_notMem_tsupport hx, deriv_of_notMem_tsupport hx⟩
  · refine ⟨univ, univ_mem, fun s _ x => Or.inr ?_⟩
    have hx : x ∉ tsupport g := fun h => hn ⟨x, h⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hx, deriv_of_notMem_tsupport hx⟩

theorem perturbed_integrable {w y g : ℝ → ℝ} {B : ℝ}
    (hw : Measurable w) (hy : Admissible w B y) (hg : ContDiff ℝ ∞ g)
    (hbound : Integrable (fun x => |w x| * (|g x| + |deriv g x|))) (s : ℝ) :
    IntervalIntegrable (perturbed w y (deriv y) g (deriv g) s) volume 0 B := by
  rw [intervalIntegrable_iff]
  have hym := (hy.1.continuousOn.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc (μ := volume)
  have hD (f : ℝ → ℝ) : Measurable (deriv f) := measurable_deriv f
  have hY : AEMeasurable (fun x => y x + s * g x) (volume.restrict (Ι 0 B)) :=
    hym.add (measurable_const.mul hg.continuous.measurable).aemeasurable
  have hR : AEMeasurable (fun x => radialNorm (y x + s * g x) (deriv y x + s * deriv g x))
      (volume.restrict (Ι 0 B)) :=
    (hY.pow_const 2 |>.add
      (((hD y).add (measurable_const.mul (hD g))).aemeasurable.pow_const 2)).sqrt
  have hM : AEStronglyMeasurable (perturbed w y (deriv y) g (deriv g) s) (volume.restrict (Ι 0 B)) :=
    (hw.aemeasurable.mul hR).aestronglyMeasurable
  have hI := (intervalIntegrable_iff.mp hy.2.2).norm.add
    ((hbound.mono_measure Measure.restrict_le_self).const_mul |s|)
  apply hI.mono' hM
  filter_upwards with x
  have hn (u v : ℝ) : 0 ≤ radialNorm u v := Real.sqrt_nonneg _
  simp only [perturbed, norm_mul, Real.norm_eq_abs, weightedArea, abs_of_nonneg (hn _ _),
    Pi.add_apply]
  calc
    _ ≤ |w x| * (radialNorm (y x) (deriv y x) + (|s * g x| + |s * deriv g x|)) :=
      mul_le_mul_of_nonneg_left (radialNorm_add_le _ _ _ _) (abs_nonneg _)
    _ = _ := by rw [abs_mul, abs_mul]; ring

noncomputable def momentum (w y : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * (deriv y x / radialNorm (y x) (deriv y x))

noncomputable def radialForce (w y : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x * (y x / radialNorm (y x) (deriv y x))

theorem stationary_of_minimizer {w y g : ℝ → ℝ} {B : ℝ}
    (hB : 0 < B) (hwM : Measurable w) (hw : ContinuousOn w (Ioo 0 B))
    (hy : Admissible w B y)
    (hmin : ∀ s, Admissible w B (fun x => y x + s * g x) →
      objective w B y ≤ objective w B (fun x => y x + s * g x))
    (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g) (hgS : tsupport g ⊆ Ioo 0 B)
    (hpos : ∀ x ∈ tsupport g, 0 < y x) :
    (∫ x in 0..B, radialForce w y x * g x + momentum w y x * deriv g x) = 0 := by
  have hyc : ContinuousOn y (Icc 0 B) := by
    simpa only [uIcc_of_le hB.le] using hy.1.continuousOn
  obtain ⟨N, hN, hp⟩ := near_zero_supported_positive hyc hg.continuous hgK hgS hpos
  have hbound := supported_bound_integrable hw hg hgK hgS
  have hyM := (hy.1.continuousOn.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc
    (μ := volume)
  have hdM : Measurable (deriv y) := measurable_deriv y
  have hgM : Measurable (deriv g) := measurable_deriv g
  have h0 : IntervalIntegrable (perturbed w y (deriv y) g (deriv g) 0) volume 0 B := by
    have he : perturbed w y (deriv y) g (deriv g) 0 = weightedArea w y := by
      funext x
      simp [perturbed, weightedArea]
    rw [he]
    exact hy.2.2
  have hdiff := area_first_variation_of_supported hN hwM.aemeasurable hyM hdM.aemeasurable
    hg.continuous.measurable.aemeasurable hgM.aemeasurable (fun s hs x _ => hp s hs x)
    hbound.intervalIntegrable h0
  have hgb : g B = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hgS h).2)
  have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hgS h).1)
  have hgAC : AbsolutelyContinuousOnInterval g 0 B :=
    ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
  have hgD (x : ℝ) : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  let F (s : ℝ) := ∫ x in 0..B, perturbed w y (deriv y) g (deriv g) s x
  have hF (s : ℝ) : F 0 ≤ F s := by
    let z (x : ℝ) := y x + s * g x
    have hdz : weightedArea w z =ᵐ[volume.restrict (Ι 0 B)]
        perturbed w y (deriv y) g (deriv g) s := by
      apply (ae_restrict_iff' measurableSet_uIoc).2
      filter_upwards [hy.1.ae_differentiableAt] with x hx hxi
      have hd : HasDerivAt z (deriv y x + s * deriv g x) x :=
        ((hx (uIoc_subset_uIcc hxi)).hasDerivAt.add ((hgD x).hasDerivAt.const_mul s))
      simpa only [weightedArea, perturbed, hd.deriv] using
        (show w x * radialNorm (z x) (deriv y x + s * deriv g x) =
          w x * radialNorm (y x + s * g x) (deriv y x + s * deriv g x) from rfl)
    have hz : Admissible w B z := by
      refine ⟨hy.1.add (hgAC.const_mul s), by simp [z, hg0, hy.2.1], ?_⟩
      exact (intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
        (perturbed_integrable hwM hy hg hbound s)).congr hdz.symm))
    have hIz := intervalIntegral.integral_congr_ae_restrict hdz
    have h : objective w B y ≤ objective w B z := hmin s hz
    unfold objective at h
    rw [hIz] at h
    simp only [z, hgb, hg0, mul_zero, add_zero] at h
    have h' : (∫ x in 0..B, weightedArea w y x) ≤ F s := by
      change (∫ x in 0..B, weightedArea w y x) + B * (y B - y 0) + B ≤
        F s + B * (y B - y 0) + B at h
      linarith
    simpa only [F, perturbed, zero_mul, add_zero, weightedArea] using h'
  have hzero := (show IsLocalMin F 0 from (show IsMinOn F univ 0 from
    fun x _ => hF x).isLocalMin univ_mem).deriv_eq_zero
  change HasDerivAt F (∫ x in 0..B, variation w y (deriv y) g (deriv g) 0 x) 0 at hdiff
  rw [hdiff.deriv] at hzero
  convert hzero using 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [variation, momentum, radialForce, zero_mul, add_zero, add_div]
  ring

end WeightedRadialVariation


/-!
A locally integrable function with vanishing weak derivative on an open
interval is constant almost everywhere. The primitive of a mean-zero smooth
test function is a compactly supported smooth test in the same interval.
-/

namespace WeightedRadialWeakDerivative

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

theorem zero_off_support {f : ℝ → ℝ} {a b x : ℝ}
    (hs : tsupport f ⊆ Ioo a b) (hx : x ∉ Ioo a b) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))

theorem zeroMean_primitive {a b : ℝ} {f : ℝ → ℝ}
    (_hab : a < b) (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioo a b) (hzero : ∫ t in a..b, f t = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      tsupport G ⊆ Ioo a b ∧ deriv G = f := by
  by_cases hKempty : (tsupport f).Nonempty
  · obtain ⟨c, hc, hmin⟩ := hfK.isCompact.exists_isMinOn hKempty
      (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport f))
    obtain ⟨d, hd, hmax⟩ := hfK.isCompact.exists_isMaxOn hKempty
      (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport f))
    have hcd : tsupport f ⊆ Icc c d := fun x hx => ⟨hmin hx, hmax hx⟩
    let G (x : ℝ) := ∫ t in a..x, f t
    have hDer (x : ℝ) : HasDerivAt G (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
        hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    have hder : deriv G = f := funext fun x => (hDer x).deriv
    have hDiff : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
      ⟨fun x => (hDer x).differentiableAt, hder ▸ hf⟩
    have houtside : Function.support G ⊆ Icc c d := by
      intro x hx
      by_contra! h
      have hzeroG : G x = 0 := by
        have hcase : x < c ∨ d < x := by
          simpa only [mem_Icc, not_and_or, not_le] using h
        rcases hcase with hleft | hright
        · change (∫ t in a..x, f t) = 0
          rw [← intervalIntegral.integral_zero]
          apply intervalIntegral.integral_congr_uIoo
          intro t ht
          have ht' : t < c := ht.2.trans_le (max_le (hs hc).1.le hleft.le)
          exact image_eq_zero_of_notMem_tsupport (fun htK => (not_le_of_gt ht') (hcd htK).1)
        · have hz : (∫ t in x..b, f t) = 0 := by
            rw [← intervalIntegral.integral_zero]
            apply intervalIntegral.integral_congr_uIoo
            intro t ht
            have ht' : d < t := (le_min hright.le (hs hd).2.le).trans_lt ht.1
            exact image_eq_zero_of_notMem_tsupport (fun htK => (not_le_of_gt ht') (hcd htK).2)
          have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hf.continuous.intervalIntegrable a x) (hf.continuous.intervalIntegrable x b)
          dsimp [G]
          linarith
      exact hx hzeroG
    have hG : tsupport G ⊆ Icc c d := closure_minimal houtside isClosed_Icc
    exact ⟨G, hDiff, isCompact_Icc.of_isClosed_subset isClosed_closure hG,
      hG.trans (fun x hx => ⟨(hs hc).1.trans_le hx.1, hx.2.trans_lt (hs hd).2⟩), hder⟩
  · have hfzero : f = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun h => hKempty ⟨x, h⟩)
    rw [hfzero]
    exact ⟨0, contDiff_const, by simp [HasCompactSupport], by simp, by simp⟩

theorem normalized_test {a b : ℝ} (hab : a < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo a b ∧ (∫ t in a..b, θ t) = 1 := by
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  obtain ⟨f, hs, hK, hf, hr, hfc⟩ := exists_contDiff_tsupport_subset
    (n := ⊤) (Ioo_mem_nhds hc.1 hc.2)
  let ξ := ∫ t in a..b, f t
  have hξ : 0 < ξ := intervalIntegral.integral_pos hab hf.continuous.continuousOn
    (fun x _ => (hr ⟨x, rfl⟩).1) ⟨c, Ioo_subset_Icc_self hc, by rw [hfc]; norm_num⟩
  let θ (x : ℝ) := ξ⁻¹ * f x
  have hθ : tsupport θ ⊆ tsupport f := tsupport_mul_subset_right
  refine ⟨θ, contDiff_const.mul hf, hK.isCompact.of_isClosed_subset isClosed_closure hθ,
    hθ.trans hs, ?_⟩
  change (∫ x in a..b, ξ⁻¹ * f x) = 1
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hξ.ne']

theorem weak_constant_of_integral_derivative_zero {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hTest : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      (∫ x in a..b, deriv g x * f x) = 0) :
    ∃ c : ℝ, f =ᵐ[volume.restrict (Ioo a b)] fun _ => c := by
  obtain ⟨θ, hθ, hθK, hθS, hθNorm⟩ := normalized_test hab
  let c := ∫ x in a..b, θ x * f x
  have hfcont : LocallyIntegrableOn (fun x => f x - c) (Ioo a b) volume := by
    have hi := (hf.sub (g := fun _ => c) intervalIntegrable_const).1
    exact (hi.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  refine ⟨c, ?_⟩
  have ha := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfcont ?_
  · apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [ha] with x hx hmem
    exact sub_eq_zero.mp (hx hmem)
  intro g hg hgK hgS
  let j := ∫ x in a..b, g x
  let z (x : ℝ) := g x - j * θ x
  have hz : ContDiff ℝ ∞ z := hg.sub (contDiff_const.mul hθ)
  have hK : IsCompact (tsupport g ∪ tsupport θ) := hgK.isCompact.union hθK.isCompact
  have hzs : tsupport z ⊆ tsupport g ∪ tsupport θ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra! h
    obtain ⟨hn₁, hn₂⟩ : x ∉ tsupport g ∧ x ∉ tsupport θ := by simpa using h
    exact hx (by simp [z, image_eq_zero_of_notMem_tsupport hn₁, image_eq_zero_of_notMem_tsupport hn₂])
  have hzmean : ∫ x in a..b, z x = 0 := by
    change (∫ x in a..b, g x - j * θ x) = 0
    rw [intervalIntegral.integral_sub (hg.continuous.intervalIntegrable _ _)
      ((hθ.continuous.intervalIntegrable a b).const_mul j),
      intervalIntegral.integral_const_mul, hθNorm, mul_one, sub_self]
  obtain ⟨G, hG, hGK, hGS, hDer⟩ := zeroMean_primitive hab hz
    (hK.of_isClosed_subset isClosed_closure hzs)
    (hzs.trans (union_subset hgS hθS)) hzmean
  have hT := hTest G hG hGK hGS
  rw [hDer] at hT
  have hgj : IntervalIntegrable (fun x => g x * f x) volume a b :=
    hf.continuousOn_mul hg.continuous.continuousOn
  have hθj : IntervalIntegrable (fun x => θ x * f x) volume a b :=
    hf.continuousOn_mul hθ.continuous.continuousOn
  have hEq : (fun x => z x * f x) = fun x => g x * f x - j * (θ x * f x) := by
    funext x
    unfold z
    ring
  rw [hEq, intervalIntegral.integral_sub hgj (hθj.const_mul j), intervalIntegral.integral_const_mul] at hT
  have hfinal : (∫ x in a..b, g x * (f x - c)) = 0 := by
    have he : (fun x => g x * (f x - c)) = fun x => g x * f x - c * g x := by funext x; ring
    rw [he, intervalIntegral.integral_sub hgj ((hg.continuous.intervalIntegrable a b).const_mul c),
      intervalIntegral.integral_const_mul]
    dsimp [j, c] at hT ⊢
    rw [mul_comm c]
    exact hT
  rw [intervalIntegral.integral_of_le hab.le] at hfinal
  have he : (∫ x in Ioc a b, g x * (f x - c)) = ∫ x, g x * (f x - c) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [zero_off_support hgS (by exact fun h => hx (Ioo_subset_Ioc_self h)), zero_mul]
  simpa only [smul_eq_mul, ← he] using hfinal

theorem weak_derivative_repr {a b : ℝ} {p q : ℝ → ℝ}
    (hab : a < b) (hp : IntervalIntegrable p volume a b)
    (hq : IntervalIntegrable q volume a b)
    (hTest : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      (∫ x in a..b, q x * g x + p x * deriv g x) = 0) :
    ∃ c : ℝ, p =ᵐ[volume.restrict (Ioo a b)] fun x => c + ∫ t in a..x, q t := by
  let Q (x : ℝ) := ∫ t in a..x, q t
  have hQ : AbsolutelyContinuousOnInterval Q a b :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hQi : IntervalIntegrable Q volume a b := hQ.continuousOn.intervalIntegrable
  have hz (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
      (hs : tsupport g ⊆ Ioo a b) :
      (∫ x in a..b, deriv g x * (p x - Q x)) = 0 := by
    have hgAC : AbsolutelyContinuousOnInterval g a b :=
      ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
    have hb : g b = 0 := zero_off_support hs (by simp)
    have ha : g a = 0 := zero_off_support hs (by simp)
    have hQtest : (∫ x in a..b, q x * g x + Q x * deriv g x) = 0 := by
      calc
        _ = ∫ x in a..b, deriv Q x * g x + Q x * deriv g x := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hq.ae_hasDerivAt_integral] with x hx hxi
          rw [(hx (uIoc_subset_uIcc hxi) a (by simp)).deriv]
        _ = 0 := by simp [hQ.integral_deriv_mul_eq_sub hgAC, ha, hb]
    have hpg : IntervalIntegrable (fun x => p x * deriv g x) volume a b :=
      hp.mul_continuousOn (hg.continuous_deriv (by simp)).continuousOn
    have hQg : IntervalIntegrable (fun x => Q x * deriv g x) volume a b :=
      hQi.mul_continuousOn (hg.continuous_deriv (by simp)).continuousOn
    have hqg : IntervalIntegrable (fun x => q x * g x) volume a b :=
      hq.mul_continuousOn hg.continuous.continuousOn
    have h := hTest g hg ‹HasCompactSupport g› hs
    rw [intervalIntegral.integral_add hqg hpg] at h
    rw [intervalIntegral.integral_add hqg hQg] at hQtest
    have hcongr : (fun x => deriv g x * (p x - Q x)) =
        fun x => p x * deriv g x - Q x * deriv g x := by
      funext x
      ring
    rw [hcongr, intervalIntegral.integral_sub hpg hQg]
    linarith
  obtain ⟨c, hc⟩ := weak_constant_of_integral_derivative_zero hab (hp.sub hQi) hz
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  exact sub_eq_iff_eq_add.mp hx

end WeightedRadialWeakDerivative


/-!
Local analytic estimates for the weighted radial-length problem in MO 84406.
-/

namespace WeightedRadialLength

open Filter Set
open scoped Topology

noncomputable def weight (x : ℝ) : ℝ :=
  Real.log (Real.sin x / (1 - Real.cos x)) + Real.pi / 2

theorem trig_bounds {x : ℝ} (hx : 0 < x) (hb : x ≤ Real.pi / 2) :
    0 < Real.sin x ∧ 0 < 1 - Real.cos x ∧ 1 ≤ Real.sin x / (1 - Real.cos x) := by
  have hp := Real.pi_pos
  have hpi : x < Real.pi := by linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx hpi
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hb⟩
  have hcos1 : Real.cos x < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, hp.le⟩ ⟨hx.le, hpi.le⟩ hx
    simpa only [Real.cos_zero] using h
  have hden := sub_pos.mpr hcos1
  have hsum : 1 ≤ Real.sin x + Real.cos x := by
    by_contra! h
    have hpr : 0 ≤ Real.sin x * Real.cos x := mul_nonneg hsin.le hcos
    have hprod : 0 < (1 - (Real.sin x + Real.cos x)) * (1 + (Real.sin x + Real.cos x)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq x]
  exact ⟨hsin, hden, (le_div_iff₀ hden).2 (by linarith)⟩

theorem weight_pos {x : ℝ} (hx : 0 < x) (hb : x ≤ Real.pi / 2) :
    0 < weight x := by
  unfold weight
  linarith [Real.pi_pos, Real.log_nonneg (trig_bounds hx hb).2.2]

theorem weight_derivative {x : ℝ} (hx : 0 < x) (hb : x ≤ Real.pi / 2) :
    HasDerivAt weight (-1 / Real.sin x) x := by
  obtain ⟨hs, hc, _⟩ := trig_bounds hx hb
  have hden := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
  have hq : HasDerivAt (fun t => Real.sin t / (1 - Real.cos t)) (-1 / (1 - Real.cos x)) x := by
    apply ((Real.hasDerivAt_sin x).div hden hc.ne').congr_deriv
    dsimp
    field_simp [hc.ne']
    nlinarith [Real.sin_sq_add_cos_sq x]
  apply ((hq.log (div_ne_zero hs.ne' hc.ne')).add_const (Real.pi / 2)).congr_deriv
  field_simp [hs.ne', hc.ne']

/-- A lower bound proportional to the distance from an endpoint. -/
theorem linear_endpoint_gap {q d : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hz : q b = 0)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt q (d x) x)
    (hle : ∀ x ∈ Ioo a b, d x ≤ -c) :
    ∀ x ∈ Icc a b, c * (b - x) ≤ q x := by
  let f (x : ℝ) := q x + c * x
  have hf (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt f (d x + c) x := by
    have h := (hd x hx).add ((hasDerivAt_id x).const_mul c)
    have he : f =ᶠ[nhds x] (q + fun t => c * id t) :=
      Filter.Eventually.of_forall fun _ => rfl
    simpa only [mul_one] using h.congr_of_eventuallyEq he
  have hanti : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hq.add (continuous_const.mul continuous_id).continuousOn) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf x hx).deriv]
      linarith [hle x hx]
  intro x hx
  have h := hanti hx (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hx.2
  dsimp [f] at h
  rw [hz] at h
  nlinarith

/-- An integrable square-root singularity in the logarithmic slope cannot force a zero. -/
theorem endpoint_positive_of_singular_slope {y d : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hy : ContinuousOn y (Icc a b)) (ha : 0 < y a)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt y (d x) x)
    (hlo : ∀ x ∈ Ioo a b, -(K * y x) / Real.sqrt (b - x) ≤ d x) :
    0 < y b := by
  let g (x : ℝ) := -2 * K * Real.sqrt (b - x)
  let f (x : ℝ) := y x * Real.exp (g x)
  have hg (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt g (K / Real.sqrt (b - x)) x := by
    have hz : 0 < b - x := sub_pos.mpr hx.2
    have hs := ((hasDerivAt_const x b).sub (hasDerivAt_id x)).sqrt hz.ne'
    apply (hs.const_mul (-2 * K)).congr_deriv
    simp only [Pi.sub_apply, id_eq, zero_sub]
    field_simp [(Real.sqrt_pos.2 hz).ne']
  have hf (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt f
        ((d x + (K * y x) / Real.sqrt (b - x)) * Real.exp (g x)) x := by
    apply ((hd x hx).mul (hg x hx).exp).congr_deriv
    ring
  have hcont : ContinuousOn f (Icc a b) := by
    apply hy.mul
    have hc : Continuous g := by unfold g; fun_prop
    exact (Real.continuous_exp.comp hc).continuousOn
  have hmono : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf x hx).deriv]
      have h := hlo x hx
      rw [neg_div] at h
      exact mul_nonneg (by linarith only [h]) (Real.exp_pos _).le
  have hcompare := hmono (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  have hfa : 0 < f a := mul_pos ha (Real.exp_pos _)
  have hfb : f b = y b := by simp [f, g]
  rw [hfb] at hcompare
  exact hfa.trans_le hcompare

theorem final_interval_of_eventually {a b : ℝ} {P : ℝ → Prop} (hab : a < b)
    (h : ∀ᶠ x in 𝓝[Icc a b] b, P x) :
    ∃ c ∈ Ioo a b, b - c ≤ 1 ∧ ∀ x ∈ Icc c b, P x := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let c := max ((a + b) / 2) (max (b - ε / 2) (b - 1))
  have hca : a < c := (show a < (a + b) / 2 by linarith).trans_le (le_max_left _ _)
  have hcb : c < b := max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hce : b - ε / 2 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc1 : b - 1 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, ⟨hca, hcb⟩, by linarith, fun x hx => ?_⟩
  apply hP
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos_of_le hx.2)]
    linarith [hx.1]
  · exact ⟨hca.le.trans hx.1, hx.2⟩

noncomputable def radialMomentumSpeed (w p : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt (w x ^ 2 - p x ^ 2)

theorem eventual_speed_lower {w w' p : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hwpos : 0 < w b) (hbound : |p b| ≤ w b)
    (hdec : w' b < 0) (hw' : ContinuousWithinAt w' (Icc a b) b)
    (hwd : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hpd : ∀ x ∈ Ioo a b, HasDerivAt p (radialMomentumSpeed w p x) x) :
    ∃ c ∈ Ioo a b, ∃ k > 0, ∀ x ∈ Ioo c b,
      k * Real.sqrt (b - x) ≤ radialMomentumSpeed w p x := by
  let z := radialMomentumSpeed w p
  have hmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hz : ContinuousOn z (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn ((hw.pow 2).sub (hp.pow 2))
  by_cases hzb : 0 < z b
  · have H : ∀ᶠ x in 𝓝[Icc a b] b, z b / 2 < z x :=
      (hz b hmem).tendsto.eventually (lt_mem_nhds (show z b / 2 < z b by linarith))
    obtain ⟨c, hc, hlen, hH⟩ := final_interval_of_eventually hab H
    refine ⟨c, hc, z b / 2, by positivity, fun x hx => ?_⟩
    have hlen' : b - x ≤ 1 := by linarith [hx.1]
    have hroot : Real.sqrt (b - x) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlen'
    have hprod : z b / 2 * Real.sqrt (b - x) ≤ z b / 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ z b / 2)
    exact hprod.trans (hH x ⟨hx.1.le, hx.2.le⟩).le
  have hzero : z b = 0 := le_antisymm (le_of_not_gt hzb) (Real.sqrt_nonneg _)
  have hsq : w b ^ 2 = p b ^ 2 := by
    have h1 : 0 ≤ p b ^ 2 := sq_nonneg _
    have h2 : p b ^ 2 ≤ w b ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have h3 := Real.sq_sqrt (sub_nonneg.mpr h2)
    change (z b) ^ 2 = w b ^ 2 - p b ^ 2 at h3
    rw [hzero] at h3
    nlinarith
  obtain ⟨s, hs, hpq⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w b + s * p b = 0 := by
    have H : (w b - p b) * (w b + p b) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp H with H | H
    · refine ⟨-1, Or.inr rfl, ?_⟩
      linarith
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using H⟩
  let q (x : ℝ) := w x + s * p x
  let r (x : ℝ) := w x - s * p x
  let η := -w' b / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hrb : r b = 2 * w b := by dsimp [r]; linarith
  have hq : ContinuousOn q (Icc a b) := hw.add (continuousOn_const.mul hp)
  have hr : ContinuousOn r (Icc a b) := hw.sub (continuousOn_const.mul hp)
  have Hr : ∀ᶠ x in 𝓝[Icc a b] b, w b < r x :=
    (hr b hmem).tendsto.eventually (lt_mem_nhds (show w b < r b by rw [hrb]; linarith))
  have Hw : ∀ᶠ x in 𝓝[Icc a b] b, w' x < -2 * η :=
    hw'.tendsto.eventually (gt_mem_nhds (show w' b < -2 * η by dsimp [η]; linarith))
  have Hz : ∀ᶠ x in 𝓝[Icc a b] b, z x < η :=
    (hz b hmem).tendsto.eventually (gt_mem_nhds (show z b < η by rw [hzero]; exact hη))
  obtain ⟨c, hc, _, H⟩ := final_interval_of_eventually hab (Hr.and (Hw.and Hz))
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
  have Hq : ∀ x ∈ Icc c b, η * (b - x) ≤ q x := by
    apply linear_endpoint_gap hc.2.le (hq.mono hsub) hpq
      (d := fun x => w' x + s * z x)
    · intro x hx
      have hx' : x ∈ Ioo a b := ⟨hc.1.trans hx.1, hx.2⟩
      have h := (hwd x hx').add ((hpd x hx').const_mul s)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · intro x hx
      obtain ⟨_, hwx, hzx⟩ := H x ⟨hx.1.le, hx.2.le⟩
      have hnon := Real.sqrt_nonneg (w x ^ 2 - p x ^ 2)
      change 0 ≤ z x at hnon
      rcases hs with hs | hs <;> rw [hs] <;> linarith
  have hk : 0 < η * w b := mul_pos hη hwpos
  refine ⟨c, hc, Real.sqrt (η * w b), Real.sqrt_pos.2 hk, fun x hx => ?_⟩
  have hq' := Hq x ⟨hx.1.le, hx.2.le⟩
  have hr' := (H x ⟨hx.1.le, hx.2.le⟩).1
  have hlower : (η * w b) * (b - x) ≤ q x * r x := by
    rw [show (η * w b) * (b - x) = (η * (b - x)) * w b by ring]
    exact mul_le_mul hq' hr'.le hwpos.le ((mul_nonneg hη.le (sub_nonneg.mpr hx.2.le)).trans hq')
  have hqr : q x * r x = w x ^ 2 - p x ^ 2 := by
    dsimp [q, r]
    rcases hs with hs | hs <;> rw [hs] <;> ring
  rw [hqr] at hlower
  simpa only [Real.sqrt_mul hk.le, radialMomentumSpeed] using Real.sqrt_le_sqrt hlower

theorem positive_endpoint_for_stationary_radius {y w w' p : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hy : ContinuousOn y (Icc a b))
    (hyi : ∀ x ∈ Ioo a b, 0 < y x)
    (hw : ContinuousOn w (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hwpos : 0 < w b) (hbound : |p b| ≤ w b)
    (hdec : w' b < 0) (hw' : ContinuousWithinAt w' (Icc a b) b)
    (hwd : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hpd : ∀ x ∈ Ioo a b, HasDerivAt p (radialMomentumSpeed w p x) x)
    (hyd : ∀ x ∈ Ioo a b,
      HasDerivAt y (p x / radialMomentumSpeed w p x * y x) x) :
    0 < y b := by
  obtain ⟨c, hc, k, hk, hspeed⟩ := eventual_speed_lower hab hw hp hwpos hbound hdec hw' hwd hpd
  let M := |p b| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hb : b ∈ Icc c b := ⟨hc.2.le, le_rfl⟩
  have hbound' : ∀ᶠ x in 𝓝[Icc c b] b, -M < p x :=
    (hp.mono (Icc_subset_Icc_left hc.1.le) b hb).tendsto.eventually
      (lt_mem_nhds (show -M < p b by dsimp [M]; linarith [neg_abs_le (p b)]))
  obtain ⟨a', ha', _, hMa⟩ := final_interval_of_eventually hc.2 hbound'
  have hs : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left (hc.1.trans ha'.1).le
  apply endpoint_positive_of_singular_slope (K := M / k) ha'.2.le (hy.mono hs)
    (hyi a' ⟨hc.1.trans ha'.1, ha'.2⟩)
  · exact fun x hx => hyd x ⟨hc.1.trans (ha'.1.trans hx.1), hx.2⟩
  · intro x hx
    let z := radialMomentumSpeed w p x
    let s := Real.sqrt (b - x)
    have hs' : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hx.2)
    have hz : k * s ≤ z := hspeed x ⟨ha'.1.trans hx.1, hx.2⟩
    have hz' : 0 < z := (mul_pos hk hs').trans_le hz
    have hy' := (hyi x ⟨hc.1.trans (ha'.1.trans hx.1), hx.2⟩).le
    have hleft : -M / (k * s) ≤ -M / z := by
      apply (div_le_div_iff₀ (mul_pos hk hs') hz').2
      exact mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hM.le)
    have hright : -M / z ≤ p x / z :=
      div_le_div_of_nonneg_right (hMa x ⟨hx.1.le, hx.2.le⟩).le hz'.le
    have hh := mul_le_mul_of_nonneg_right (hleft.trans hright) hy'
    change -(M / k * y x) / s ≤ p x / z * y x
    rw [show -(M / k * y x) / s = -M / (k * s) * y x by
      field_simp [hk.ne', hs'.ne']]
    exact hh

end WeightedRadialLength


namespace WeightedRadialVariation

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

theorem hasDerivAt_of_ac_of_ae_eq_continuous {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ContinuousOn g (Ioo a b))
    (heq : deriv f =ᵐ[volume.restrict (Ioo a b)] g) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt f (g x) x := by
  have hgx := hg.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hd : HasDerivAt (fun z => ∫ t in x..z, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg _ hx) hgx
  apply (hd.const_add (f x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  have hsub : uIcc x z ⊆ Ioo a b := by
    intro t ht
    exact ⟨(lt_min hx.1 hz.1).trans_le ht.1, ht.2.trans_lt (max_lt hx.2 hz.2)⟩
  have hsub' : uIcc x z ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact hsub.trans Ioo_subset_Icc_self
  have heq' : deriv f =ᵐ[volume.restrict (Ι x z)] g :=
    ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans hsub) heq
  have h := (hf.mono hsub').integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict heq'] at h
  linarith

theorem momentum_force_bounds (w y d : ℝ) :
    |w * (d / radialNorm y d)| ≤ |w| ∧ |w * (y / radialNorm y d)| ≤ |w| := by
  have h (u : ℝ) (hu : |u| ≤ radialNorm y d) : |w * (u / radialNorm y d)| ≤ |w| := by
    have hnon : 0 ≤ radialNorm y d := Real.sqrt_nonneg _
    rw [abs_mul, abs_div, abs_of_nonneg hnon]
    by_cases hn : radialNorm y d = 0
    · simp [hn]
    · have hdiv : |u| / radialNorm y d ≤ 1 :=
        (div_le_iff₀ (lt_of_le_of_ne hnon (Ne.symm hn))).2 (by simpa only [one_mul] using hu)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv (abs_nonneg w)
  exact ⟨h d (abs_le_radialNorm_right y d), h y (abs_le_radialNorm_left y d)⟩

theorem algebraic_radial_eq {y d w : ℝ} (hy : 0 < y) (hw : 0 < w) :
    let p := w * (d / radialNorm y d)
    let q := w * (y / radialNorm y d)
    q = Real.sqrt (w ^ 2 - p ^ 2) ∧ d = p / q * y := by
  dsimp only
  have hN := radialNorm_pos (v := d) hy
  have hN2 : (radialNorm y d) ^ 2 = y ^ 2 + d ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hq : 0 ≤ w * (y / radialNorm y d) := by positivity
  have hP : (w * (d / radialNorm y d)) ^ 2 + (w * (y / radialNorm y d)) ^ 2 = w ^ 2 := by
    field_simp [hN.ne']
    rw [hN2]
    ring
  have hE : w ^ 2 - (w * (d / radialNorm y d)) ^ 2 = (w * (y / radialNorm y d)) ^ 2 := by
    linarith
  constructor
  · rw [hE, Real.sqrt_sq hq]
  · field_simp [hN.ne', hy.ne', hw.ne']

theorem momentum_force_intervalIntegrable {a b : ℝ} {w y : ℝ → ℝ}
    (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hy : AbsolutelyContinuousOnInterval y a b) :
    IntervalIntegrable (momentum w y) volume a b ∧
      IntervalIntegrable (radialForce w y) volume a b := by
  have hsub : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self
  have hwM := (hw.mono hsub).aemeasurable measurableSet_uIoc (μ := volume)
  have hyM := (hy.continuousOn.mono uIoc_subset_uIcc).aemeasurable measurableSet_uIoc (μ := volume)
  have hdM : Measurable (deriv y) := measurable_deriv y
  have hR : AEMeasurable (fun x => radialNorm (y x) (deriv y x))
      (volume.restrict (Ι a b)) :=
    ((hyM.pow_const 2).add (hdM.aemeasurable.pow_const 2)).sqrt
  have hi := intervalIntegrable_iff.mp (hw.abs.intervalIntegrable_of_Icc (μ := volume) hab.le)
  constructor <;> apply intervalIntegrable_iff.mpr
  · apply hi.mono' (hwM.mul (hdM.aemeasurable.div hR)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (momentum_force_bounds (w x) (y x) (deriv y x)).1
  · apply hi.mono' (hwM.mul (hyM.div hR)).aestronglyMeasurable
    exact Eventually.of_forall fun x => (momentum_force_bounds (w x) (y x) (deriv y x)).2

theorem strict_momentum_interior {a b : ℝ} {w w' P : ℝ → ℝ}
    (hbound : ∀ x ∈ Icc a b, |P x| ≤ w x)
    (hw' : ∀ x ∈ Ioo a b, w' x < 0)
    (hwd : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hPd : ∀ x ∈ Ioo a b, HasDerivAt P (WeightedRadialLength.radialMomentumSpeed w P x) x)
    {x : ℝ} (hx : x ∈ Ioo a b) : |P x| < w x := by
  have hle := hbound x (Ioo_subset_Icc_self hx)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hz : WeightedRadialLength.radialMomentumSpeed w P x = 0 := by
    unfold WeightedRadialLength.radialMomentumSpeed
    rw [← heq, sq_abs, sub_self, Real.sqrt_zero]
  have hp := hz ▸ hPd x hx
  have hh (s : ℝ) (hs : s = 1 ∨ s = -1) (he : w x + s * P x = 0) : False := by
    let gap (t : ℝ) := w t + s * P t
    have hd : HasDerivAt gap (w' x) x := by
      change HasDerivAt (w + fun t => s * P t) (w' x) x
      simpa only [mul_zero, add_zero] using (hwd x hx).add (hp.const_mul s)
    have hm : IsLocalMin gap x := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      change w x + s * P x ≤ w t + s * P t
      rw [he]
      have hb := hbound t (Ioo_subset_Icc_self ht)
      rcases hs with hs | hs <;> rw [hs] <;> linarith [le_abs_self (P t), neg_le_abs (P t)]
    exact (hw' x hx).ne (hd.deriv.symm.trans hm.deriv_eq_zero)
  by_cases hp : 0 ≤ P x
  · exact hh (-1) (Or.inr rfl) (by rw [abs_of_nonneg hp] at heq; linarith)
  · exact hh 1 (Or.inl rfl) (by rw [abs_of_neg (lt_of_not_ge hp)] at heq; linarith)

theorem regular_stationary_radius {a b : ℝ} {w w' y : ℝ → ℝ}
    (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (hwd : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hwdec : ∀ x ∈ Ioo a b, w' x < 0)
    (hy : AbsolutelyContinuousOnInterval y a b) (hypos : ∀ x ∈ Ioo a b, 0 < y x)
    (hweak : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      (∫ x in a..b, radialForce w y x * g x + momentum w y x * deriv g x) = 0) :
    ∃ P : ℝ → ℝ, ContinuousOn P (Icc a b) ∧ (∀ x ∈ Icc a b, |P x| ≤ w x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt P (WeightedRadialLength.radialMomentumSpeed w P x) x) ∧
      (∀ x ∈ Ioo a b, HasDerivAt y (P x / WeightedRadialLength.radialMomentumSpeed w P x * y x) x) := by
  obtain ⟨hp, hq⟩ := momentum_force_intervalIntegrable hab hw hy
  obtain ⟨c, hc⟩ := WeightedRadialWeakDerivative.weak_derivative_repr hab hp hq hweak
  let P (x : ℝ) := c + ∫ t in a..x, radialForce w y t
  let Q := WeightedRadialLength.radialMomentumSpeed w P
  have hP : AbsolutelyContinuousOnInterval P a b :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc a b) from
      contDiff_const.contDiffOn).absolutelyContinuousOnInterval.add
      (hq.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hP.continuousOn
  have haein := ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo
  have hboundAE : (fun x => min |P x| (w x)) =ᵐ[volume.restrict (Ioo a b)] fun x => |P x| := by
    filter_upwards [hc, haein] with x hx hxi
    change momentum w y x = P x at hx
    have hb := (momentum_force_bounds (w x) (y x) (deriv y x)).1
    rw [← hx]
    exact min_eq_left (hb.trans_eq (abs_of_pos (hwpos x (Ioo_subset_Icc_self hxi))))
  have hboundAE' : (fun x => min |P x| (w x)) =ᵐ[volume.restrict (Icc a b)] fun x => |P x| := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hboundAE
  have hminc : ContinuousOn (fun x => min |P x| (w x)) (Icc a b) := by
    have hcont : ContinuousOn (fun x => (|P x| + w x - abs (|P x| - w x)) / 2) (Icc a b) :=
      ((hPc.abs.add hw).sub (hPc.abs.sub hw).abs).div_const 2
    apply hcont.congr
    intro x _
    dsimp
    rcases le_total |P x| (w x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hBeq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hboundAE' hminc hPc.abs
  have hB (x : ℝ) (hx : x ∈ Icc a b) : |P x| ≤ w x := min_eq_left_iff.mp (hBeq hx)
  have hQc : ContinuousOn Q (Icc a b) :=
    ((hw.pow 2).sub (hPc.pow 2)).sqrt
  have hPQ : deriv P =ᵐ[volume.restrict (Ioo a b)] Q := by
    have had := ae_restrict_of_ae (s := Ioo a b) hq.ae_hasDerivAt_integral
    filter_upwards [hc, haein, had] with x hpx hx hdx
    have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx
    rw [((hdx hx' a (by simp)).const_add c).deriv]
    change momentum w y x = P x at hpx
    obtain ⟨hqa, _⟩ := algebraic_radial_eq (d := deriv y x) (hypos x hx)
      (hwpos x (Ioo_subset_Icc_self hx))
    change radialForce w y x = Real.sqrt (w x ^ 2 - momentum w y x ^ 2) at hqa
    simpa only [Q, WeightedRadialLength.radialMomentumSpeed, hpx] using hqa
  have hPd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt P (Q x) x :=
    hasDerivAt_of_ac_of_ae_eq_continuous hab hP (hQc.mono Ioo_subset_Icc_self) hPQ hx
  have hQpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < Q x := by
    have hs := strict_momentum_interior hB hwdec hwd hPd hx
    have hpos := hwpos x (Ioo_subset_Icc_self hx)
    unfold Q WeightedRadialLength.radialMomentumSpeed
    apply Real.sqrt_pos.2
    have h := mul_pos (sub_pos.mpr hs) (add_pos_of_pos_of_nonneg hpos (abs_nonneg (P x)))
    nlinarith [sq_abs (P x)]
  let V (x : ℝ) := P x / Q x * y x
  have hyc : ContinuousOn y (Ioo a b) := by
    apply hy.continuousOn.mono
    rw [uIcc_of_le hab.le]
    exact Ioo_subset_Icc_self
  have hVc : ContinuousOn V (Ioo a b) :=
    (((hPc.mono Ioo_subset_Icc_self).div (hQc.mono Ioo_subset_Icc_self)
      (fun x hx => (hQpos x hx).ne'))).mul hyc
  have hyV : deriv y =ᵐ[volume.restrict (Ioo a b)] V := by
    filter_upwards [hc, haein] with x hpx hx
    change momentum w y x = P x at hpx
    obtain ⟨hqa, hyad⟩ := algebraic_radial_eq (d := deriv y x) (hypos x hx)
      (hwpos x (Ioo_subset_Icc_self hx))
    change radialForce w y x = Real.sqrt (w x ^ 2 - momentum w y x ^ 2) at hqa
    change deriv y x = momentum w y x / radialForce w y x * y x at hyad
    simpa only [V, Q, WeightedRadialLength.radialMomentumSpeed, hqa, hpx] using hyad
  exact ⟨P, hPc, hB, hPd, fun x hx => hasDerivAt_of_ac_of_ae_eq_continuous hab hy hVc hyV hx⟩

end WeightedRadialVariation


namespace WeightedRadialVariation

open Filter MeasureTheory Set WeightedRadialLength
open scoped ContDiff Interval Topology

theorem first_zero_of_nonpositive {B : ℝ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 B)) (h0 : y 0 = 1) {r : ℝ}
    (hr : r ∈ Icc 0 B) (hy0 : y r ≤ 0) :
    ∃ T ∈ Ioc 0 B, y T = 0 ∧ ∀ x ∈ Ioo 0 T, 0 < y x := by
  have zeroBefore (x : ℝ) (hx : x ∈ Icc 0 B) (hyx : y x ≤ 0) :
      ∃ s ∈ Icc 0 x, y s = 0 :=
    intermediate_value_Icc' hx.1 (hy.mono (Icc_subset_Icc_right hx.2))
      ⟨hyx, by rw [h0]; norm_num⟩
  obtain ⟨s, hs, hys⟩ := zeroBefore r hr hy0
  let Z := Icc 0 B ∩ y ⁻¹' ({0} : Set ℝ)
  have hZc : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hZn : Z.Nonempty :=
    ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, hys⟩
  obtain ⟨T, hT, hTmin⟩ := hZc.exists_isMinOn hZn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) Z)
  have hTy : y T = 0 := hT.2
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hT.1.1 ?_
    intro he
    rw [← he, h0] at hTy
    norm_num at hTy
  refine ⟨T, ⟨hTpos, hT.1.2⟩, hTy, ?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∈ Icc 0 B := ⟨hx.1.le, hx.2.le.trans hT.1.2⟩
  obtain ⟨s, hs, hsy⟩ := zeroBefore x hx' h
  have hsZ : s ∈ Z := ⟨⟨hs.1, hs.2.trans hx'.2⟩, hsy⟩
  have hle : T ≤ s := hTmin hsZ
  exact (not_le_of_gt hx.2) (hle.trans hs.2)

theorem restrict_integral_of_supported {a b B : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : b ≤ B)
    (hs : Function.support f ⊆ Ioo a b) :
    (∫ x in a..b, f x) = ∫ x in 0..B, f x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hB]
  have h₁ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (s := Ioc a b) (f := f) fun x hx => by
      by_contra hf
      exact hx (Ioo_subset_Ioc_self (hs hf))
  have h₂ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (s := Ioc 0 B) (f := f) fun x hx => by
      by_contra hf
      exact hx ⟨ha.trans_lt (hs hf).1, (hs hf).2.le.trans hb⟩
  exact h₁.trans h₂.symm

theorem weight_measurable : Measurable weight :=
  (Real.measurable_log.comp (Real.continuous_sin.measurable.div
    (measurable_const.sub Real.continuous_cos.measurable))).add measurable_const

theorem weight_intervalIntegrable : IntervalIntegrable weight volume 0 (Real.pi / 2) := by
  have hden : AnalyticOnNhd ℝ (fun x => 1 - Real.cos x) (uIcc 0 (Real.pi / 2)) :=
    analyticOnNhd_const.sub Real.analyticOnNhd_cos
  have hquot : MeromorphicOn (fun x => Real.sin x / (1 - Real.cos x)) (uIcc 0 (Real.pi / 2)) :=
    Real.analyticOnNhd_sin.meromorphicOn.div hden.meromorphicOn
  exact hquot.intervalIntegrable_log.add intervalIntegrable_const

theorem weightedArea_intervalIntegrable_of_c1 {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 1 y (Icc 0 (Real.pi / 2))) :
    IntervalIntegrable (weightedArea weight y) volume 0 (Real.pi / 2) := by
  let B := Real.pi / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hd := hy.continuousOn_derivWithin (uniqueDiffOn_Icc hB) (by simp)
  let N (x : ℝ) := radialNorm (y x) (derivWithin y (Icc 0 B) x)
  have hnc : ContinuousOn N (Icc 0 B) := ((hy.continuousOn.pow 2).add (hd.pow 2)).sqrt
  have hwI : IntervalIntegrable weight volume 0 B := weight_intervalIntegrable
  have hi : IntervalIntegrable (fun x => weight x * N x) volume 0 B :=
    hwI.mul_continuousOn (by simpa only [uIcc_of_le hB.le] using hnc)
  apply intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hi).congr ?_)
  rw [uIoc_of_le hB.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 B) measurableSet_Ioo] with x hx
  have hn : Icc 0 B ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
  simp [N, weightedArea, derivWithin_of_mem_nhds hn]

theorem positive_of_variational_minimum {y : ℝ → ℝ}
    (hy : Admissible weight (Real.pi / 2) y)
    (hmin : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioo 0 (Real.pi / 2) → ∀ s,
      Admissible weight (Real.pi / 2) (fun x => y x + s * g x) →
      objective weight (Real.pi / 2) y ≤ objective weight (Real.pi / 2) (fun x => y x + s * g x)) :
    ∀ x ∈ Icc 0 (Real.pi / 2), 0 < y x := by
  let B := Real.pi / 2
  let D (x : ℝ) := -1 / Real.sin x
  have hB : 0 < B := by dsimp [B]; positivity
  have hyB : AbsolutelyContinuousOnInterval y 0 B := hy.1
  have hyc : ContinuousOn y (Icc 0 B) := by simpa only [uIcc_of_le hB.le] using hyB.continuousOn
  have hW : ContinuousOn weight (Ioo 0 B) :=
    continuousOn_of_forall_continuousAt fun _ hx => (weight_derivative hx.1 hx.2.le).continuousAt
  intro x hx
  by_contra! h
  obtain ⟨T, hT, hT0, hTy⟩ := first_zero_of_nonpositive hyc hy.2.1 hx h
  obtain ⟨a, ha0, haT⟩ := exists_between hT.1
  have hsub : Icc a T ⊆ Icc 0 B := Icc_subset_Icc ha0.le hT.2
  have hsubO : Ioo a T ⊆ Ioo 0 B := Ioo_subset_Ioo ha0.le hT.2
  have hyAC : AbsolutelyContinuousOnInterval y a T := by
    apply hyB.mono
    simpa only [uIcc_of_le haT.le, uIcc_of_le hB.le] using hsub
  have hwc : ContinuousOn weight (Icc a T) :=
    continuousOn_of_forall_continuousAt fun _ ht =>
      (weight_derivative (ha0.trans_le ht.1) (ht.2.trans hT.2)).continuousAt
  have hwpos (t : ℝ) (ht : t ∈ Icc a T) : 0 < weight t :=
    weight_pos (ha0.trans_le ht.1) (ht.2.trans hT.2)
  have hwd (t : ℝ) (ht : t ∈ Ioo a T) : HasDerivAt weight (D t) t :=
    weight_derivative (ha0.trans ht.1) (ht.2.le.trans hT.2)
  have hneg (t : ℝ) (ht : t ∈ Icc a T) : D t < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (trig_bounds (ha0.trans_le ht.1) (ht.2.trans hT.2)).1
  have hypos (t : ℝ) (ht : t ∈ Ioo a T) : 0 < y t := hTy t ⟨ha0.trans ht.1, ht.2⟩
  have hweak (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
      (hgS : tsupport g ⊆ Ioo a T) :
      (∫ t in a..T, radialForce weight y t * g t + momentum weight y t * deriv g t) = 0 := by
    have hgSB := hgS.trans hsubO
    have hstat := stationary_of_minimizer hB weight_measurable hW hy
      (hmin g hg hgK hgSB) hg hgK hgSB (fun t ht => hypos t (hgS ht))
    have hs : Function.support (fun t => radialForce weight y t * g t +
        momentum weight y t * deriv g t) ⊆ Ioo a T := by
      intro t ht
      by_contra hn
      have hnt : t ∉ tsupport g := fun ht => hn (hgS ht)
      apply ht
      change radialForce weight y t * g t + momentum weight y t * deriv g t = 0
      simp [image_eq_zero_of_notMem_tsupport hnt, deriv_of_notMem_tsupport hnt]
    exact (restrict_integral_of_supported haT.le hB.le ha0.le hT.2 hs).trans hstat
  obtain ⟨P, hPc, hPbd, hPd, hyd⟩ :=
    regular_stationary_radius haT hwc hwpos hwd
      (fun t ht => hneg t (Ioo_subset_Icc_self ht)) hyAC hypos hweak
  have hTT : T ∈ Icc a T := ⟨haT.le, le_rfl⟩
  have hDc : ContinuousWithinAt D (Icc a T) T := by
    have hD : ContinuousAt (fun t => (-1 : ℝ) / Real.sin t) T :=
      continuousAt_const.div Real.continuous_sin.continuousAt (trig_bounds hT.1 hT.2).1.ne'
    exact hD.continuousWithinAt
  have := positive_endpoint_for_stationary_radius haT (hyc.mono hsub) hypos hwc hPc
    (hwpos T hTT) (hPbd T hTT) (hneg T hTT) hDc hwd hPd hyd
  exact this.ne' hT0

noncomputable def originalFunctional (y : ℝ → ℝ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), weightedArea weight y x + (Real.pi / 2) * deriv y x + 1

/-- In the admissible C¹ class, every finite-energy minimizer of MO 84406 is strictly positive.
In particular no minimizer satisfies the additional zero terminal condition. -/
theorem mo84406_c1_minimizer_positive {y : ℝ → ℝ}
    (hyC : ContDiffOn ℝ 1 y (Icc 0 (Real.pi / 2))) (hy0 : y 0 = 1)
    (hmin : ∀ z : ℝ → ℝ, ContDiffOn ℝ 1 z (Icc 0 (Real.pi / 2)) → z 0 = 1 →
      originalFunctional y ≤ originalFunctional z) :
    ∀ x ∈ Icc 0 (Real.pi / 2), 0 < y x := by
  have hB : 0 ≤ Real.pi / 2 := by positivity
  have hyu : ContDiffOn ℝ 1 y (uIcc 0 (Real.pi / 2)) := by
    simpa only [uIcc_of_le hB] using hyC
  have hyAC : AbsolutelyContinuousOnInterval y 0 (Real.pi / 2) :=
    hyu.absolutelyContinuousOnInterval
  have hy : Admissible weight (Real.pi / 2) y :=
    ⟨hyAC, hy0, weightedArea_intervalIntegrable_of_c1 hyC⟩
  apply positive_of_variational_minimum hy
  intro g hg _ _ s hz
  have hg1 : ContDiffOn ℝ 1 g (Icc 0 (Real.pi / 2)) :=
    (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have hc := hyC.add (contDiffOn_const.mul hg1 : ContDiffOn ℝ 1 (fun x => s * g x) _)
  rw [objective_eq_integral hy, objective_eq_integral hz]
  exact hmin _ hc hz.2.1

end WeightedRadialVariation


theorem OMA.solution : type_of% @OMA.S_mo_84406.main := by
  intro y hy hmin
  have hpos := WeightedRadialVariation.mo84406_c1_minimizer_positive hy.1 hy.2
    (fun z hz h0 => hmin z ⟨hz, h0⟩)
  exact (hpos _ ⟨by positivity, le_rfl⟩).ne'
