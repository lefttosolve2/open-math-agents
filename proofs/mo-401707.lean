import OMAStatements.S_mo_401707
import Mathlib

/-! Proof (of the negated claim). Take `φ x = ‖x‖² - 1`, `W = {1/2 ≤ ‖x‖ ≤ 2}` and `f` the indicator
of the unit circle `S = φ⁻¹{0}`; `f` is integrable since `S` is Lebesgue-null. All hypotheses hold
(the gradient `2x` is nonzero on `W`, and the level sets `‖x‖² = 1 + t` lie in `W` for `|t| < 1/2`).
For `t ≠ 0` the level set misses `S`, so its integral is `0`; at `t = 0` the integral is the
(finite, positive) one-dimensional Hausdorff measure of `S`. So the integrals do not converge to
the value at `0`.

Bounds on `μH[1] S`: the 1-Lipschitz projection `x ↦ x₀` maps `S` onto `[-1, 1]`, giving
`μH[1] S ≥ 2`; and `S` is contained in the image of `[-π, π]` under the 1-Lipschitz map
`θ ↦ (cos θ, sin θ)`, giving `μH[1] S ≤ 2π`. -/

open MeasureTheory Metric Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro h
  set S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1 with hSdef
  have hSmeas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  -- lower bound
  have hP : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) => x 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    have := PiLp.norm_apply_le (x - y) 0
    simpa [Real.norm_eq_abs] using this
  have hsub : Icc (-1 : ℝ) 1 ⊆ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) '' S := by
    intro a ha
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    refine ⟨!₂[a, Real.sqrt (1 - a ^ 2)], ?_, by simp⟩
    simp only [hSdef, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt h1]
  have hpos : (2 : ENNReal) ≤ μH[1] S := by
    have h1 := hP.hausdorffMeasure_image_le (d := 1) zero_le_one S
    have h2 : μH[1] (Icc (-1 : ℝ) 1) ≤
        μH[1] ((fun x : EuclideanSpace ℝ (Fin 2) => x 0) '' S) := measure_mono hsub
    rw [hausdorffMeasure_real, Real.volume_Icc] at h2
    rw [hausdorffMeasure_real] at h1
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    calc (2 : ENNReal) = ENNReal.ofReal (1 - (-1)) := by norm_num
      _ ≤ _ := h2
      _ ≤ _ := h1
  -- upper bound
  have hγ : LipschitzWith 1 (fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have key : dist (!₂[Real.cos s, Real.sin s]) (!₂[Real.cos t, Real.sin t]) =
        Real.sqrt ((Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2) := by
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [key, Real.dist_eq, NNReal.coe_one, one_mul]
    have hid : (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 =
        2 - 2 * Real.cos (s - t) := by
      rw [Real.cos_sub]
      linear_combination (Real.sin_sq_add_cos_sq s) + (Real.sin_sq_add_cos_sq t)
    have hc := Real.one_sub_sq_div_two_le_cos (x := s - t)
    rw [hid, ← Real.sqrt_sq (abs_nonneg (s - t)), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcov : S ⊆ (fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]) '' Icc (-Real.pi) Real.pi := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [hSdef] using hx
    set z : ℂ := ⟨x 0, x 1⟩ with hz
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x
      rw [hx1, Fin.sum_univ_two] at this
      simpa [sq_abs] using this.symm
    have hz1 : ‖z‖ = 1 := by
      have h2 : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [hz]
        nlinarith [hxsq]
      have := norm_nonneg z
      nlinarith [h2]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz1
      exact zero_ne_one hz1
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    ext i
    fin_cases i
    · show Real.cos (Complex.arg z) = x 0
      rw [Complex.cos_arg hz0, hz1, div_one]
    · show Real.sin (Complex.arg z) = x 1
      rw [Complex.sin_arg, hz1, div_one]
  have hfin : μH[1] S < ⊤ := by
    have h1 := hγ.hausdorffMeasure_image_le (d := 1) zero_le_one (Icc (-Real.pi) Real.pi)
    rw [hausdorffMeasure_real, Real.volume_Icc] at h1
    calc μH[1] S ≤ μH[1] ((fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]) '' Icc (-Real.pi) Real.pi) :=
          measure_mono hcov
      _ ≤ _ := h1
      _ < ⊤ := by simp
  -- the counterexample data
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1 with hφ
  set W : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} with hW
  have hφS : φ ⁻¹' {0} = S := by
    ext x
    simp only [hφ, hSdef, mem_preimage, mem_singleton_iff, mem_sphere_zero_iff_norm, sub_eq_zero]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero
  have hnon : (φ ⁻¹' ({0} : Set ℝ)).Nonempty := by
    rw [hφS]
    use EuclideanSpace.single 0 1
    simp [hSdef]
  have hWc : IsCompact W := by
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      simp only [mem_closedBall, dist_zero_right]
      exact hx.2
  have hint : φ ⁻¹' ({0} : Set ℝ) ⊆ interior W := by
    rw [hφS]
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [hSdef] using hx
    refine interior_maximal (t := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}) (fun y (hy : 1 / 2 < ‖y‖ ∧ ‖y‖ < 2) =>
      (⟨hy.1.le, hy.2.le⟩ : 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2))
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) ?_
    exact ⟨by rw [hx1]; norm_num, by rw [hx1]; norm_num⟩
  have hcd : ContDiffOn ℝ 1 φ W := ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
  have hder : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx h0
    have hd : HasFDerivAt φ (2 • innerSL ℝ x) x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 1
    rw [hd.fderiv] at h0
    have h2 := congrArg (fun L => L x) h0
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, ContinuousLinearMap.zero_apply,
      real_inner_self_eq_norm_sq] at h2
    have h4 : (2 : ℝ) * ‖x‖ ^ 2 = 0 := by
      rw [← h2, nsmul_eq_mul]
      norm_num
    have h3 : (1 / 2 : ℝ) ≤ ‖x‖ := hx.1
    nlinarith
  have hlev : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W := by
    refine ⟨1 / 2, by norm_num, fun t ht x hx => ?_⟩
    simp only [mem_preimage, mem_singleton_iff, hφ] at hx
    rw [abs_lt] at ht
    have hn := norm_nonneg x
    constructor <;> nlinarith
  have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = 0 :=
    Measure.addHaar_sphere _ _ _
  have hf : Integrable (S.indicator fun _ => (1 : ℝ)) := by
    rw [integrable_indicator_iff hSmeas]
    show Integrable _ (volume.restrict S)
    rw [Measure.restrict_eq_zero.mpr hS0]
    exact integrable_zero_measure
  have key := h φ W hnon hWc hint hcd hder hlev (S.indicator fun _ => (1 : ℝ)) hf
  have hzero : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ∫ x in φ ⁻¹' {t}, S.indicator (fun _ => (1 : ℝ)) x ∂μH[1] = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    apply Set.indicator_of_notMem
    intro hxS
    have hx1 : ‖x‖ = 1 := by simpa [hSdef] using hxS
    simp only [mem_preimage, mem_singleton_iff, hφ, hx1] at hx
    norm_num at hx
    exact ht hx.symm
  have hlim0 := tendsto_nhds_unique key
    (tendsto_const_nhds.congr' (hzero.mono fun t ht => ht.symm))
  rw [hφS, setIntegral_congr_fun hSmeas (fun x hx => Set.indicator_of_mem hx _),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    ENNReal.toReal_eq_zero_iff] at hlim0
  rcases hlim0 with h0 | htop
  · rw [h0] at hpos
    norm_num at hpos
  · rw [htop] at hfin
    exact lt_irrefl _ hfin
