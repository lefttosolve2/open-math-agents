import OMAStatements.S_mo_365103

-- Problem: mo-365103 (statement written in this run, statements/mo-365103.lean)
-- Credit: @julianibarz

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Mo365103

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

noncomputable def diagonal (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) : H →L[ℂ] H := by
  have pointwise (x : H) (k : ℕ) : ‖a k * x k‖ ≤ ‖((C : ℂ) • x) k‖ := by
    change ‖a k * x k‖ ≤ ‖(C : ℂ) * x k‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
  let f (x : H) : H := ⟨fun k => a k * x k, (lp.memℓp ((C : ℂ) • x)).mono' (pointwise x)⟩
  refine LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y => lp.ext (funext (fun k => mul_add (a k) (x k) (y k)))
      map_smul' := fun c x => lp.ext (funext (fun k => by
        change a k * (c * x k) = c * (a k * x k)
        ring)) }
    C (fun x => ?_)
  change ‖f x‖ ≤ C * ‖x‖
  have hb := lp.norm_mono (p := 2) (by norm_num) (x := f x)
    (y := (C : ℂ) • x) (pointwise x)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hb
  exact hb

@[simp] lemma diagonal_apply (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) (x : H) (k : ℕ) : diagonal a C hC ha x k = a k * x k :=
  rfl

lemma norm_diagonal (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ k, ‖a k‖ ≤ C) : ‖diagonal a C hC ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  calc
    ‖diagonal a C hC ha x‖ ≤ ‖(C : ℂ) • x‖ := by
      apply lp.norm_mono (p := 2) (by norm_num)
      intro k
      rw [diagonal_apply]
      change ‖a k * x k‖ ≤ ‖(C : ℂ) * x k‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
    _ = C * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]

noncomputable def evolution (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0)
    (t : NNReal) : H →L[ℂ] H :=
  diagonal (fun k => Complex.exp (a k * (t : ℝ))) 1 zero_le_one (fun k => by
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp, Complex.mul_re]
    simpa using mul_nonpos_of_nonpos_of_nonneg (ha k) t.2)

@[simp] lemma evolution_apply (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0)
    (t : NNReal) (x : H) (k : ℕ) :
    evolution a ha t x k = Complex.exp (a k * (t : ℝ)) * x k := rfl

lemma evolution_single (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0)
    (t : NNReal) (k : ℕ) (z : ℂ) :
    evolution a ha t (lp.single (E := fun _ : ℕ => ℂ) 2 k z) =
      lp.single (E := fun _ : ℕ => ℂ) 2 k (Complex.exp (a k * (t : ℝ)) * z) := by
  apply lp.ext
  funext j
  by_cases hj : j = k
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

lemma evolution_contract (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0) (t : NNReal) :
    ‖evolution a ha t‖ ≤ 1 := norm_diagonal _ _ _ _

lemma evolution_semigroup (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0) :
    OMA.S_mo_365103.IsContractionSemigroup H (evolution a ha) where
  zero := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    simp
  add := by
    intro s t
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    simp [mul_add, Complex.exp_add, mul_assoc]
  contraction := evolution_contract a ha
  strong_cont := by
    intro x
    let xfin (s : Finset ℕ) : H := ∑ k ∈ s, lp.single 2 k (x k)
    have hx : Tendsto xfin atTop (𝓝 x) :=
      lp.hasSum_single (by norm_num) x
    have hU : TendstoUniformly (fun s t => evolution a ha t (xfin s))
        (fun t => evolution a ha t x) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with s hs t
      simp only [dist_eq_norm] at hs ⊢
      rw [← map_sub]
      calc
        ‖evolution a ha t (x - xfin s)‖ ≤ ‖evolution a ha t‖ * ‖x - xfin s‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖x - xfin s‖ := by
          simpa using mul_le_mul_of_nonneg_right (evolution_contract a ha t)
            (norm_nonneg (x - xfin s))
        _ < ε := by rwa [norm_sub_rev]
    apply hU.continuous
    apply Filter.Eventually.frequently
    refine Filter.Eventually.of_forall fun s => ?_
    simp only [xfin, map_sum, evolution_single]
    apply continuous_finsetSum
    intro k _
    exact (lp.singleContinuousLinearMap (𝕜 := ℂ) (fun _ : ℕ => ℂ) 2 k).continuous.comp
      ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))).mul
        continuous_const)

lemma norm_inv_sub (z : ℂ) (hz : z.re ≤ 0) : ‖(1 - z)⁻¹‖ ≤ 1 := by
  have hb : 1 ≤ ‖1 - z‖ := by
    have h := Complex.re_le_norm (1 - z)
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith
  rw [norm_inv]
  simpa using (inv_anti₀ (by norm_num : (0 : ℝ) < 1) hb)

noncomputable def laplace (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0) : H →L[ℂ] H :=
  diagonal (fun k => (1 - a k)⁻¹) 1 zero_le_one (fun k => norm_inv_sub (a k) (ha k))

@[simp] lemma laplace_apply (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0) (x : H) (k : ℕ) :
    laplace a ha x k = (1 - a k)⁻¹ * x k := rfl

lemma laplace_eq (a : ℕ → ℂ) (ha : ∀ k, (a k).re ≤ 0) (x : H) :
    laplace a ha x = OMA.S_mo_365103.resolvent (evolution a ha) x := by
  let f (t : ℝ) : H := Real.exp (-t) • evolution a ha t.toNNReal x
  have hf : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hc : Continuous f := continuous_neg.rexp.smul
      ((evolution_semigroup a ha).strong_cont x |>.comp continuous_real_toNNReal)
    refine ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const ‖x‖).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [show ‖f t‖ = Real.exp (-t) * ‖evolution a ha t.toNNReal x‖ by
      simp [f, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]]
    gcongr
    calc
      ‖evolution a ha t.toNNReal x‖ ≤ ‖evolution a ha t.toNNReal‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖x‖ := by
        simpa using mul_le_mul_of_nonneg_right (evolution_contract a ha t.toNNReal)
          (norm_nonneg x)
  apply lp.ext
  funext k
  let ev := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k
  change (1 - a k)⁻¹ * x k = ev (∫ t in Set.Ioi (0 : ℝ), f t)
  rw [← ev.integral_comp_comm hf]
  have hb : (a k - 1).re < 0 := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [ha k]
  have hval : (∫ t in Set.Ioi (0 : ℝ), Complex.exp ((a k - 1) * t)) = (1 - a k)⁻¹ := by
    rw [integral_exp_mul_complex_Ioi hb]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_eq_mul_inv, neg_one_mul, ← inv_neg, neg_sub]
  calc
    (1 - a k)⁻¹ * x k =
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp ((a k - 1) * t) * x k := by
      rw [integral_mul_const, hval]
    _ = ∫ t in Set.Ioi (0 : ℝ), ev (f t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 ≤ t := (Set.mem_Ioi.mp ht).le
      change Complex.exp ((a k - 1) * t) * x k =
        (Real.exp (-t) : ℂ) * (Complex.exp (a k * (t.toNNReal : ℝ)) * x k)
      rw [Real.coe_toNNReal _ ht', Complex.ofReal_exp, Complex.ofReal_neg,
        show (a k - 1) * (t : ℂ) = -(t : ℂ) + a k * t by ring,
        Complex.exp_add, mul_assoc]

noncomputable def rate (k : ℕ) : ℂ := -((k : ℂ) + 1)

noncomputable def changedRate (n k : ℕ) : ℂ :=
  if k = n then ((k : ℂ) + 1) * Complex.I else rate k

lemma rate_re (k : ℕ) : (rate k).re ≤ 0 := by
  simp only [rate, Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma changedRate_re (n k : ℕ) : (changedRate n k).re ≤ 0 := by
  by_cases h : k = n
  · simp [changedRate, h, Complex.mul_re]
  · simpa [changedRate, h] using rate_re k

lemma inv_rate_bound (n : ℕ) : ‖(1 - rate n)⁻¹‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (by positivity)
  have h := Complex.re_le_norm (1 - rate n)
  have hr : (1 - rate n).re = 1 - -((n : ℝ) + 1) := by
    simp only [Complex.sub_re, Complex.one_re, rate, Complex.neg_re, Complex.add_re,
      Complex.natCast_re]
  rw [hr] at h
  linarith

lemma inv_changedRate_bound (n : ℕ) :
    ‖(1 - changedRate n n)⁻¹‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (by positivity)
  have h := Complex.abs_im_le_norm (1 - changedRate n n)
  have him : (1 - changedRate n n).im = -((n : ℝ) + 1) := by
    simp [changedRate, Complex.mul_im]
  rw [him, abs_neg, abs_of_nonneg (by positivity)] at h
  exact h

lemma laplace_diff_le (n : ℕ) :
    ‖laplace (changedRate n) (changedRate_re n) - laplace rate rate_re‖ ≤ 2 / ((n : ℝ) + 1) := by
  let a (k : ℕ) : ℂ := (1 - changedRate n k)⁻¹ - (1 - rate k)⁻¹
  have ha (k : ℕ) : ‖a k‖ ≤ 2 / ((n : ℝ) + 1) := by
    by_cases hk : k = n
    · subst k
      calc
        ‖a n‖ ≤ ‖(1 - changedRate n n)⁻¹‖ + ‖(1 - rate n)⁻¹‖ := norm_sub_le _ _
        _ ≤ ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ :=
          add_le_add (inv_changedRate_bound n) (inv_rate_bound n)
        _ = _ := by rw [div_eq_mul_inv, two_mul]
    · simpa [a, changedRate, hk] using (show (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) by positivity)
  have hd :
      laplace (changedRate n) (changedRate_re n) - laplace rate rate_re =
        diagonal a (2 / ((n : ℝ) + 1)) (by positivity) ha := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    change laplace (changedRate n) (changedRate_re n) x k - laplace rate rate_re x k = _
    simp [a, sub_mul]
  rw [hd]
  exact norm_diagonal _ _ _ _

lemma evolution_diff_ge (t : NNReal) (n : ℕ) :
    1 - Real.exp (-(t : ℝ)) ≤
      ‖evolution (changedRate n) (changedRate_re n) t - evolution rate rate_re t‖ := by
  let e : H := lp.single 2 n (1 : ℂ)
  let D := evolution (changedRate n) (changedRate_re n) t - evolution rate rate_re t
  have he : ‖e‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hn : ‖D e n‖ ≤ ‖D‖ := calc
    ‖D e n‖ ≤ ‖D e‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖D‖ := by simpa [he] using ContinuousLinearMap.le_opNorm D e
  have hcoord : D e n =
      Complex.exp (changedRate n n * (t : ℝ)) - Complex.exp (rate n * (t : ℝ)) := by
    change evolution (changedRate n) (changedRate_re n) t e n -
      evolution rate rate_re t e n = _
    simp [e]
  have ht₁ : ‖Complex.exp (changedRate n n * (t : ℝ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, changedRate]
  have ht₂ : ‖Complex.exp (rate n * (t : ℝ))‖ ≤ Real.exp (-(t : ℝ)) := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re]
    simp [rate]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.2]
  calc
    1 - Real.exp (-(t : ℝ)) ≤
        ‖Complex.exp (changedRate n n * (t : ℝ))‖ - ‖Complex.exp (rate n * (t : ℝ))‖ := by
      linarith
    _ ≤ ‖D e n‖ := by rw [hcoord]; exact norm_sub_norm_le _ _
    _ ≤ ‖D‖ := hn

end Mo365103

open Mo365103 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365103.main) := by
  intro h
  have hb : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  have hlim :
      Tendsto (fun n => ‖laplace (changedRate n) (changedRate_re n) - laplace rate rate_re‖)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => norm_nonneg _) laplace_diff_le
  obtain ⟨t, ht, hconv⟩ :=
    h H (fun n => evolution (changedRate n) (changedRate_re n)) (evolution rate rate_re)
      (fun n => laplace (changedRate n) (changedRate_re n)) (laplace rate rate_re)
      (fun n => evolution_semigroup (changedRate n) (changedRate_re n))
      (evolution_semigroup rate rate_re)
      (fun n => laplace_eq (changedRate n) (changedRate_re n)) (laplace_eq rate rate_re) hlim
  have hz : 1 - Real.exp (-t) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hconv (fun n => by
      simpa only [Real.coe_toNNReal _ ht.le] using evolution_diff_ge t.toNNReal n)
  have hexp : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith
  linarith
