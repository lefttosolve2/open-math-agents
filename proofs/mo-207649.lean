import OMAStatements.S_mo_207649

namespace GaussianMaxProof

open MeasureTheory ProbabilityTheory Set OMA.S_mo_207649
open scoped ENNReal NNReal

noncomputable abbrev standard : Measure ℝ := gaussianReal 0 1

noncomputable def secondCoordinate (x y : ℝ) : ℝ := x / 2 + (Real.sqrt 3 / 2) * y

theorem secondCoordinate_law (x : ℝ) :
    standard.map (secondCoordinate x) = gaussianReal (x / 2) (3/4) := by
  have h : secondCoordinate x = (· + x / 2) ∘ (fun y => (Real.sqrt 3 / 2) * y) := by
    ext y
    simp [secondCoordinate, add_comm]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), standard,
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · ring
  · apply NNReal.eq
    simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)]

theorem density_product (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF (x / 2) (3/4) y =
      ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x^2 - x*y + y^2) / (3/2))) := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, mul_one, sub_zero]
  have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * (3/4)) =
      Real.pi * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    have he : 2 * Real.pi * (2 * Real.pi * (3 / 4)) = Real.pi ^ 2 * 3 := by ring
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
  calc
    _ = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * (3/4)))) *
        Real.exp (-(x^2 / 2) - (y - x/2)^2 / (2*(3/4))) := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, one_div]
          congr 2; ring
    _ = _ := by rw [hs]; congr 2; ring

theorem product_tail (h k : ℝ) :
    (standard.prod standard) {p : ℝ × ℝ | h < p.1 ∧ k < secondCoordinate p.1 p.2} =
      correlatedTail h k := by
  let S : Set (ℝ × ℝ) := {p | h < p.1 ∧ k < secondCoordinate p.1 p.2}
  have hRotate : Measurable (fun p : ℝ × ℝ => secondCoordinate p.1 p.2) := by
    unfold secondCoordinate
    fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const hRotate)
  have hm : Measurable (fun x => standard (Prod.mk x ⁻¹' S)) := measurable_measure_prodMk_left hS
  have hslice (x : ℝ) :
      standard (Prod.mk x ⁻¹' S) =
        (Ioi h).indicator (fun t => gaussianReal (t / 2) (3/4) (Ioi k)) x := by
    by_cases hx : x ∈ Ioi h
    · rw [indicator_of_mem hx]
      change standard {y | h < x ∧ k < secondCoordinate x y} = _
      have hx' : h < x := hx
      simp only [hx', true_and]
      change standard (secondCoordinate x ⁻¹' Ioi k) = _
      rw [← Measure.map_apply (f := secondCoordinate x) (by unfold secondCoordinate; fun_prop) measurableSet_Ioi,
        secondCoordinate_law]
    · rw [indicator_of_notMem hx]
      change standard {y | h < x ∧ k < secondCoordinate x y} = 0
      have hx' : ¬h < x := hx
      simp [hx']
  change (standard.prod standard) S = _
  rw [Measure.prod_apply hS]
  have houter : standard = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  calc
    _ = ∫⁻ x, standard (Prod.mk x ⁻¹' S) ∂(volume.withDensity (gaussianPDF 0 1)) := by
      exact congrArg (fun μ : Measure ℝ => ∫⁻ x, standard (Prod.mk x ⁻¹' S) ∂μ) houter
    _ = ∫⁻ x, gaussianPDF 0 1 x * standard (Prod.mk x ⁻¹' S) :=
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm
    _ = ∫⁻ x in Ioi h, gaussianPDF 0 1 x * gaussianReal (x/2) (3/4) (Ioi k) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro x
      rw [hslice]
      by_cases hx : x ∈ Ioi h <;> simp [hx]
    _ = correlatedTail h k := by
      unfold correlatedTail
      apply lintegral_congr
      intro x
      rw [gaussianReal_apply _ (by norm_num : (3/4 : ℝ≥0) ≠ 0), ← lintegral_const_mul _
        (measurable_gaussianPDF _ _)]
      exact lintegral_congr (density_product x)

noncomputable def weighted (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

theorem weighted_apply (a w : Fin 3 → ℝ) : weighted a w = ∑ i, a i * w i := by
  simp [weighted]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 800000 in
theorem standardized_pair_law (W : Fin 3 → Ω → ℝ)
    (hind : iIndepFun W P) (hW : ∀ i, HasLaw (W i) standard P)
    (a b : Fin 3 → ℝ)
    (haa : ∑ i, a i * a i = 1) (hbb : ∑ i, b i * b i = 1)
    (hab : ∑ i, a i * b i = 0) :
    HasLaw (fun w => (weighted a (W · w), weighted b (W · w)))
      (standard.prod standard) P := by
  have hwg (i) : HasGaussianLaw (W i) P := (hW i).hasGaussianLaw
  have hpair := (hind.hasGaussianLaw hwg).map_fun ((weighted a).prod (weighted b))
  change HasGaussianLaw (fun w => (weighted a (W · w), weighted b (W · w))) P at hpair
  have hLp (i) : MemLp (W i) 2 P := (hwg i).memLp_two
  have hWmean (i) : ∫ w, W i w ∂P = 0 := by
    rw [(hW i).integral_eq]
    exact integral_id_gaussianReal
  have hWcov (i j : Fin 3) : cov[W i, W j; P] = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, covariance_self (hW i).aemeasurable,
        ← variance_id_map (hW i).aemeasurable, (hW i).map_eq]
      simp [standard, variance_id_gaussianReal]
    · rw [if_neg hij]
      exact (hind.indepFun hij).covariance_eq_zero (hLp i) (hLp j)
  have hweighted_mean (c : Fin 3 → ℝ) :
      ∫ w, weighted c (W · w) ∂P = 0 := by
    simp_rw [weighted_apply]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hWmean, mul_zero]
      simp
    · exact fun i _ => (hwg i).integrable.const_mul _
  have hweighted_cov (c d : Fin 3 → ℝ) :
      cov[fun w => weighted c (W · w), fun w => weighted d (W · w); P] =
        ∑ i, c i * d i := by
    simp_rw [weighted_apply]
    rw [covariance_fun_sum_fun_sum (fun i => (hLp i).const_mul _) (fun i => (hLp i).const_mul _)]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hWcov, mul_ite, mul_one, mul_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  have hA : HasLaw (fun w => weighted a (W · w)) standard P := by
    refine ⟨hpair.fst.aemeasurable, ?_⟩
    rw [hpair.fst.map_eq_gaussianReal, hweighted_mean,
      ← covariance_self hpair.fst.aemeasurable, hweighted_cov, haa]
    simp [standard]
  have hB : HasLaw (fun w => weighted b (W · w)) standard P := by
    refine ⟨hpair.snd.aemeasurable, ?_⟩
    rw [hpair.snd.map_eq_gaussianReal, hweighted_mean,
      ← covariance_self hpair.snd.aemeasurable, hweighted_cov, hbb]
    simp [standard]
  exact (hpair.indepFun_of_covariance_eq_zero (by rw [hweighted_cov, hab])).hasLaw_prod hA hB

end GaussianMaxProof

open MeasureTheory ProbabilityTheory Set GaussianMaxProof OMA.S_mo_207649
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_207649.main := by
  intro Ω _ P _ m σ hσ X hind hX
  let d := Real.sqrt 2
  let e := Real.sqrt 3
  have hd : 0 < d := Real.sqrt_pos.2 (by norm_num)
  have he : 0 < e := Real.sqrt_pos.2 (by norm_num)
  have hd2 : d^2 = 2 := Real.sq_sqrt (by norm_num)
  have he2 : e^2 = 3 := Real.sq_sqrt (by norm_num)
  let W (i : Fin 3) (w : Ω) := (X i w - m i) / σ
  have hindW : iIndepFun W P :=
    hind.comp (fun i x => (x - m i) / σ) (fun i => by fun_prop)
  have hW (i) : HasLaw (W i) standard P := by
    have hsub : HasLaw (fun x => x - m i) (gaussianReal 0 ((σ^2).toNNReal))
        (gaussianReal (m i) ((σ^2).toNNReal)) :=
      ⟨by fun_prop, by rw [gaussianReal_map_sub_const, sub_self]⟩
    have hdiv : HasLaw (fun x => x / σ) standard (gaussianReal 0 ((σ^2).toNNReal)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_div_const, zero_div, standard]
      congr 1
      rw [Real.toNNReal_of_nonneg (sq_nonneg σ), div_self]
      intro hzero
      exact (pow_ne_zero 2 hσ.ne') (congrArg (fun v : ℝ≥0 => (v : ℝ)) hzero)
    exact hdiv.comp (hsub.comp (hX i))
  let a : Fin 3 → ℝ := ![d⁻¹, -d⁻¹, 0]
  let b : Fin 3 → ℝ := ![(d*e)⁻¹, (d*e)⁻¹, -2*(d*e)⁻¹]
  have haa : ∑ i, a i * a i = 1 := by
    simp [Fin.sum_univ_three, a]
    field_simp
    nlinarith
  have hbb : ∑ i, b i * b i = 1 := by
    simp [Fin.sum_univ_three, b]
    field_simp
    nlinarith [congrArg (· * e^2) hd2]
  have hab : ∑ i, a i * b i = 0 := by
    simp [Fin.sum_univ_three, a, b]
  have hlaw := standardized_pair_law W hindW hW a b haa hbb hab
  let h := (m 1 - m 0)/(d*σ)
  let k := (m 2 - m 0)/(d*σ)
  let S : Set (ℝ × ℝ) := {p | h < p.1 ∧ k < secondCoordinate p.1 p.2}
  have hRotate : Measurable (fun p : ℝ × ℝ => secondCoordinate p.1 p.2) := by
    unfold secondCoordinate
    fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const hRotate)
  have hz (w : Ω) :
      weighted a (W · w) = ((X 0 w - X 1 w) + (m 1 - m 0))/(d*σ) := by
    simp [weighted_apply, Fin.sum_univ_three, a, W]
    field_simp
    ring
  have hr (w : Ω) : secondCoordinate (weighted a (W · w)) (weighted b (W · w)) =
      ((X 0 w - X 2 w) + (m 2 - m 0))/(d*σ) := by
    simp [secondCoordinate, weighted_apply, Fin.sum_univ_three, a, b, W]
    change _ / 2 + (e/2) * _ = _
    field_simp
    ring
  change _ = correlatedTail h k
  rw [← product_tail, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS]
  congr 1
  ext w
  change (X 1 w < X 0 w ∧ X 2 w < X 0 w) ↔
    h < weighted a (W · w) ∧ k < secondCoordinate (weighted a (W · w)) (weighted b (W · w))
  rw [hr, hz]
  dsimp [h, k]
  simp only [div_lt_div_iff_of_pos_right (mul_pos hd hσ)]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
