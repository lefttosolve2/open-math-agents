import OMAStatements.S_mo_146805

-- Proof of MathOverflow 146805 against pending PR 119148 (verified faithful).
-- Monotonicity of Gaussian integrability in t -> upper interval (t_*, 1);
-- integration by parts in x; Fubini with exact kernel K(y);
-- substitution u = (t - t_0)/sqrt(1 - t^2) proves K(y) <= 0 for y < w and K(y) >= 0 for y >= w;
-- integral K = 0 gives ||K||_1 = 2 * integral_{y >= w} K(y) <= 8 * sqrt(pi).

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Mo146805Proof

/-! ### Basic Gaussian integrals and derivatives -/

lemma integrable_exp_neg_half_sq :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  convert h using 1
  ext x
  congr 1
  ring

lemma hasDerivAt_neg_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (hp.neg.div_const 2).congr_deriv (by ring)
  exact h1.exp.neg.congr_deriv (by ring)

lemma tendsto_exp_neg_half_sq_atTop :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    refine Filter.eventually_atTop.mpr ⟨max 1 (2 * |b| + 1), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 * |b| + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hsq_ge : x ≤ x ^ 2 := by nlinarith
    have hb : -|b| ≤ b := neg_abs_le b
    linarith
  exact Real.tendsto_exp_atBot.comp hsq

lemma tendsto_exp_neg_half_sq_atBot :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have h := tendsto_exp_neg_half_sq_atTop.comp tendsto_neg_atBot_atTop
  convert h using 1
  ext x
  simp [Function.comp_def]

lemma integrableOn_Ioi_mul_exp_neg_half_sq :
    IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
  refine integrableOn_Ioi_deriv_of_nonneg
    (g := fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (g' := fun x : ℝ => x * Real.exp (-x ^ 2 / 2))
    (a := 0) (l := 0) ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.comp (by fun_prop)).neg.continuousWithinAt
  · exact fun x _ => hasDerivAt_neg_exp_neg_half_sq x
  · exact fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
  · simpa using tendsto_exp_neg_half_sq_atTop.neg

lemma integral_Ioi_mul_exp_neg_half_sq :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (g' := fun x : ℝ => x * Real.exp (-x ^ 2 / 2))
    (a := 0) (l := 0)
    (Real.continuous_exp.comp (by fun_prop)).neg.continuousWithinAt
    (fun x _ => hasDerivAt_neg_exp_neg_half_sq x)
    (fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)
    (by simpa using tendsto_exp_neg_half_sq_atTop.neg)
  simpa using h

lemma integrable_abs_mul_exp_neg_half_sq :
    Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
  have hpos : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
    refine integrableOn_Ioi_mul_exp_neg_half_sq.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hneg : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Iio 0) volume := by
    have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0)
      (f := fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2))
    have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    have h1 : IntegrableOn (fun x : ℝ => |-x| * Real.exp (-(-x) ^ 2 / 2)) (Iio 0) volume :=
      hcomp.mpr hpos
    convert h1 using 1
    ext x
    simp
  have hzero : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) {0} volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  have hunion : IntegrableOn (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) ((Ioi 0 ∪ Iio 0) ∪ {0}) volume :=
    (hpos.union hneg).union hzero
  have hcov : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) ∪ {0} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  rw [hcov, integrableOn_univ] at hunion
  exact hunion

lemma integrable_mul_exp_neg_half_sq :
    Integrable (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) volume := by
  refine integrable_abs_mul_exp_neg_half_sq.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma integral_abs_mul_exp_neg_half_sq :
    ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) = 2 := by
  have hpos : ∫ x in Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])]
    exact integral_Ioi_mul_exp_neg_half_sq
  have hneg : ∫ x in Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
    have hIio : ∫ x in Iio (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
      have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) (Ioi 0)
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre, hpos] at hmp
      convert hmp using 1
      refine setIntegral_congr_fun measurableSet_Iio fun x _ => ?_
      simp
    rw [MeasureTheory.integral_Iic_eq_integral_Iio, hIio]
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic integrable_abs_mul_exp_neg_half_sq
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := Set.compl_Iic
  rw [hcompl, hneg, hpos] at hsplit
  linarith

lemma integral_mul_exp_neg_half_sq :
    ∫ x : ℝ, x * Real.exp (-x ^ 2 / 2) = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) volume
  have h1 : (fun x : ℝ => -x * Real.exp (-(-x) ^ 2 / 2)) =
      fun x => -(x * Real.exp (-x ^ 2 / 2)) := by ext x; ring
  rw [h1, integral_neg] at hneg
  linarith

/-! ### Inner integrand, monotonicity of integrability in `t`, and IBP -/

noncomputable def inner (g : ℝ → ℝ) (w t x : ℝ) : ℝ :=
  deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)

noncomputable def kernel (n : ℕ) (w t y : ℝ) : ℝ :=
  t ^ n * (y - t * w) / (Real.sqrt (1 - t ^ 2)) ^ 3 *
    Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2)))

lemma integrable_comp_mul_left_of_measurable {f : ℝ → ℝ} (hm : Measurable f)
    {s : ℝ} (hs : 0 < s) (hf : Integrable f volume) :
    Integrable (fun x : ℝ => f (s * x)) volume := by
  refine ⟨(hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let g : ℕ → ℝ → ℝ := fun k y => Set.indicator (Icc (-(k : ℝ)) (k : ℝ)) (fun z => min |f z| (k : ℝ)) y
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k =>
    ((hm.abs).min measurable_const).indicator measurableSet_Icc
  have hg_nn : ∀ k y, 0 ≤ g k y := fun k y =>
    Set.indicator_nonneg (fun z _ => le_min (abs_nonneg _) (Nat.cast_nonneg k)) y
  have hg_le : ∀ k y, g k y ≤ |f y| := fun k y => by
    by_cases hy : y ∈ Icc (-(k : ℝ)) (k : ℝ)
    · simp only [g, Set.indicator_of_mem hy]; exact min_le_left _ _
    · simp [g, hy, abs_nonneg]
  have hf_abs : Integrable (fun y : ℝ => |f y|) volume := by
    simpa [Real.norm_eq_abs] using hf.norm
  have hg_int : ∀ k : ℕ, Integrable (g k) volume := fun k =>
    hf_abs.mono' (hg_meas k).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k y)]; exact hg_le k y)
  have hg_comp_int : ∀ k : ℕ, Integrable (fun x : ℝ => g k (s * x)) volume := fun k => by
    have hbdd : Integrable (Set.indicator (Icc (-(k : ℝ) / s) ((k : ℝ) / s)) (fun _ : ℝ => (k : ℝ))) volume :=
      (integrableOn_const (C := (k : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hbdd.mono' ((hg_meas k).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k (s * x))]
    by_cases hx : s * x ∈ Icc (-(k : ℝ)) (k : ℝ)
    · have hx' : x ∈ Icc (-(k : ℝ) / s) ((k : ℝ) / s) := by
        constructor
        · rw [div_le_iff₀ hs]; linarith [hx.1]
        · rw [le_div_iff₀ hs]; linarith [hx.2]
      simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact min_le_right _ _
    · simp [g, hx]
      exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg k) x
  have hmono : Monotone (fun k x => ENNReal.ofReal (g k (s * x))) := by
    intro k₁ k₂ hk x
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx1 : s * x ∈ Icc (-(k₁ : ℝ)) (k₁ : ℝ)
    · have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
      have hx2 : s * x ∈ Icc (-(k₂ : ℝ)) (k₂ : ℝ) := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      simp only [g, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
      exact min_le_min (le_refl _) hk'
    · simp [g, hx1, hg_nn]
  have hsup : (fun x : ℝ => ‖f (s * x)‖ₑ) = fun x => ⨆ k : ℕ, ENNReal.ofReal (g k (s * x)) := by
    ext x
    rw [Real.enorm_eq_ofReal_abs]
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (hg_le k (s * x)))
    obtain ⟨k, hk⟩ := exists_nat_gt (max |s * x| |f (s * x)|)
    have h1 : |s * x| ≤ (k : ℝ) := (le_max_left _ _).trans hk.le
    have h2 : |f (s * x)| ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have hmem : s * x ∈ Icc (-(k : ℝ)) (k : ℝ) := abs_le.mp h1
    have hval : g k (s * x) = |f (s * x)| := by
      simp only [g, Set.indicator_of_mem hmem, min_eq_left h2]
    rw [← hval]
    exact le_iSup (fun m => ENNReal.ofReal (g m (s * x))) k
  have hlint : ∫⁻ x : ℝ, ‖f (s * x)‖ₑ = ⨆ k : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (g k (s * x)) := by
    rw [hsup]
    exact lintegral_iSup (fun k => ((hg_meas k).comp (measurable_const.mul measurable_id)).ennreal_ofReal) hmono
  rw [hlint]
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (@ENNReal.ofReal_lt_top (s⁻¹ * ∫ y : ℝ, |f y|))
  rw [← ofReal_integral_eq_lintegral_ofReal (hg_comp_int k) (Eventually.of_forall fun x => hg_nn k (s * x))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hch := Measure.integral_comp_mul_left (g k) s
  rw [abs_inv, abs_of_pos hs, smul_eq_mul] at hch
  rw [hch]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
  exact integral_mono (hg_int k) hf_abs (hg_le k)

lemma integrable_inner_iff {g : ℝ → ℝ} {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (inner g w t) volume ↔
      Integrable (fun y : ℝ => deriv g y * Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2)))) volume := by
  set s := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  let f : ℝ → ℝ := fun y => deriv g y * Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2)))
  have hf_meas : Measurable f := by
    unfold f
    exact (measurable_deriv g).mul (by measurability)
  have hcomp : inner g w t = fun x => f (s * x + t * w) := by
    ext x
    dsimp [inner, f]
    have hsdef : Real.sqrt (1 - t ^ 2) = s := rfl
    have h1 : s * x + t * w = t * w + x * s := by ring
    have h2 : -(s * x + t * w - t * w) ^ 2 / (2 * (1 - t ^ 2)) = -x ^ 2 / 2 := by
      have : (s * x + t * w - t * w) ^ 2 = s ^ 2 * x ^ 2 := by ring
      rw [this, hs2]
      field_simp [h1t.ne']
    rw [h2, h1, hsdef]
  rw [hcomp]
  have hshift_iff : Integrable (fun z : ℝ => f (z + t * w)) volume ↔ Integrable f volume := by
    have hmp := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) (-(t * w))).integrable_comp_emb
      (MeasurableEquiv.subRight (-(t * w))).measurableEmbedding (g := f)
    simpa [Function.comp_def, sub_neg_eq_add] using hmp
  rw [← hshift_iff]
  constructor
  · intro h
    have hmeas_c : Measurable (fun x : ℝ => f (s * x + t * w)) :=
      hf_meas.comp ((measurable_const.mul measurable_id).add measurable_const)
    have hinv := integrable_comp_mul_left_of_measurable hmeas_c (inv_pos.mpr hspos) h
    convert hinv using 1
    ext z
    rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
  · intro h
    have hmeas_s : Measurable (fun z : ℝ => f (z + t * w)) :=
      hf_meas.comp (measurable_id.add measurable_const)
    exact integrable_comp_mul_left_of_measurable hmeas_s hspos h

lemma integrable_inner_mono {g : ℝ → ℝ} {w t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (h12 : t₁ < t₂) (ht₂1 : t₂ < 1)
    (hint : Integrable (inner g w t₁) volume) :
    Integrable (inner g w t₂) volume := by
  rw [integrable_inner_iff ht₁0 (lt_trans h12 ht₂1)] at hint
  rw [integrable_inner_iff (lt_trans ht₁0 h12) ht₂1]
  have h1t₁ : 0 < 1 - t₁ ^ 2 := by nlinarith
  have h1t₂ : 0 < 1 - t₂ ^ 2 := by nlinarith
  have hlt : 1 - t₂ ^ 2 < 1 - t₁ ^ 2 := by nlinarith
  let a : ℝ := 1 / (2 * (1 - t₂ ^ 2)) - 1 / (2 * (1 - t₁ ^ 2))
  have ha : 0 < a := by
    dsimp [a]
    rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  let b : ℝ := -(t₂ * w) / (1 - t₂ ^ 2) + (t₁ * w) / (1 - t₁ ^ 2)
  let c : ℝ := (t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2)) - (t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2))
  let C : ℝ := Real.exp (-(c - b ^ 2 / (4 * a)))
  have hC_bound : ∀ y : ℝ,
      Real.exp (-(y - t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2))) ≤
        C * Real.exp (-(y - t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2))) := by
    intro y
    dsimp [C]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hquad : (y - t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2)) - (y - t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2)) =
        a * (y + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
      have h1 : (y - t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2)) - (y - t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2)) =
          a * y ^ 2 + b * y + c := by
        dsimp [a, b, c]
        field_simp [h1t₁.ne', h1t₂.ne']
        ring
      rw [h1]
      field_simp [ha.ne']
      ring
    have hsq : 0 ≤ a * (y + b / (2 * a)) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    rw [neg_div, neg_div]
    linarith
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ => deriv g y * Real.exp (-(y - t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2)))) volume :=
    (measurable_deriv g).aestronglyMeasurable.mul (by fun_prop)
  refine (hint.norm.const_mul C).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |deriv g y| * Real.exp (-(y - t₂ * w) ^ 2 / (2 * (1 - t₂ ^ 2)))
      ≤ |deriv g y| * (C * Real.exp (-(y - t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2)))) :=
        mul_le_mul_of_nonneg_left (hC_bound y) (abs_nonneg _)
    _ = C * (|deriv g y| * Real.exp (-(y - t₁ * w) ^ 2 / (2 * (1 - t₁ ^ 2)))) := by ring

lemma integral_inner_ibp {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {n : ℕ} {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hint : Integrable (inner g w t) volume) :
    t ^ n * ∫ x : ℝ, inner g w t x = ∫ y : ℝ, g y * kernel n w t y := by
  set s := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM 0)
  let u : ℝ → ℝ := fun x => g (t * w + x * s) * Real.exp (-x ^ 2 / 2)
  let u' : ℝ → ℝ := fun x =>
    s * inner g w t x - g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2))
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    have hlin : HasDerivAt (fun z : ℝ => t * w + z * s) s x := by
      simpa using (hasDerivAt_id x).mul_const s |>.const_add (t * w)
    have hgc : HasDerivAt (fun z : ℝ => g (t * w + z * s)) (deriv g (t * w + x * s) * s) x :=
      (hg (t * w + x * s)).hasDerivAt.comp x hlin
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z ^ 2 / 2)) (-(x * Real.exp (-x ^ 2 / 2))) x := by
      have h := (hasDerivAt_neg_exp_neg_half_sq x).neg
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp
    exact (hgc.mul hexp).congr_deriv (by dsimp [u', inner]; ring)
  have hterm2_int : Integrable (fun x : ℝ => g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2))) volume := by
    refine (integrable_abs_mul_exp_neg_half_sq.const_mul M).mono'
      ((hg.continuous.comp (by fun_prop)).aestronglyMeasurable.mul (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM _) (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)
  have hu'_int : Integrable u' volume := (hint.const_mul s).sub hterm2_int
  have hu_top : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => M * Real.exp (-x ^ 2 / 2)) (fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
    · simpa using tendsto_exp_neg_half_sq_atTop.const_mul M
  have hu_bot : Tendsto u atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun x => M * Real.exp (-x ^ 2 / 2)) (fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
    · simpa using tendsto_exp_neg_half_sq_atBot.const_mul M
  have hftc := integral_of_hasDerivAt_of_tendsto hu_deriv hu'_int hu_bot hu_top
  rw [sub_self] at hftc
  have hsub_int : ∫ x : ℝ, u' x = s * (∫ x : ℝ, inner g w t x) -
      ∫ x : ℝ, g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2)) := by
    dsimp [u']
    rw [integral_sub (hint.const_mul s) hterm2_int, integral_const_mul]
  have hibp : ∫ x : ℝ, inner g w t x =
      s⁻¹ * ∫ x : ℝ, g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2)) := by
    have heq : s * ∫ x : ℝ, inner g w t x =
        ∫ x : ℝ, g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2)) := by linarith
    calc ∫ x : ℝ, inner g w t x
        = s⁻¹ * (s * ∫ x : ℝ, inner g w t x) := (inv_mul_cancel_left₀ hspos.ne' _).symm
      _ = s⁻¹ * ∫ x : ℝ, g (t * w + x * s) * (x * Real.exp (-x ^ 2 / 2)) := by rw [heq]
  rw [hibp]
  have hch := Measure.integral_comp_mul_left (fun z : ℝ => g (z + t * w) * kernel n w t (z + t * w)) s
  rw [abs_inv, abs_of_pos hspos, smul_eq_mul,
    integral_add_right_eq_self (fun y => g y * kernel n w t y) (t * w)] at hch
  have hrhs : ∫ y : ℝ, g y * kernel n w t y =
      s * ∫ x : ℝ, g (s * x + t * w) * kernel n w t (s * x + t * w) := by
    rw [hch, mul_inv_cancel_left₀ hspos.ne']
  rw [hrhs, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  ext x
  dsimp [kernel]
  have hsdef : Real.sqrt (1 - t ^ 2) = s := rfl
  have h1 : s * x + t * w = t * w + x * s := by ring
  have h2 : s * x + t * w - t * w = x * s := by ring
  have h3 : -(x * s) ^ 2 / (2 * (1 - t ^ 2)) = -x ^ 2 / 2 := by
    have : (x * s) ^ 2 = s ^ 2 * x ^ 2 := by ring
    rw [this, hs2]
    field_simp [h1t.ne']
  rw [hsdef, h2, h1, h3]
  field_simp [hspos.ne']

/-! ### Integrability of `kernel` on `Ioo tStar 1 × ℝ` and Fubini -/

lemma integral_abs_kernel {n : ℕ} {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ y : ℝ, |kernel n w t y| = 2 * t ^ n / Real.sqrt (1 - t ^ 2) := by
  set s := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hch := Measure.integral_comp_mul_left (fun z : ℝ => |kernel n w t (z + t * w)|) s
  rw [abs_inv, abs_of_pos hspos, smul_eq_mul,
    integral_add_right_eq_self (fun y => |kernel n w t y|) (t * w)] at hch
  have hrhs : ∫ y : ℝ, |kernel n w t y| = s * ∫ x : ℝ, |kernel n w t (s * x + t * w)| := by
    field_simp [hspos.ne'] at hch ⊢
    linarith
  rw [hrhs]
  have hsimp : (fun x : ℝ => |kernel n w t (s * x + t * w)|) =
      fun x => (t ^ n / s ^ 2) * (|x| * Real.exp (-x ^ 2 / 2)) := by
    ext x
    dsimp [kernel]
    have h1 : s * x + t * w - t * w = x * s := by ring
    have h2 : -(x * s) ^ 2 / (2 * (1 - t ^ 2)) = -x ^ 2 / 2 := by
      have : (x * s) ^ 2 = s ^ 2 * x ^ 2 := by ring
      rw [this, hs2]
      field_simp [h1t.ne']
    have hsdef : Real.sqrt (1 - t ^ 2) = s := rfl
    rw [hsdef, h1, h2, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos ht0 n), abs_of_pos hspos, abs_of_pos (pow_pos hspos 3)]
    field_simp [hspos.ne']
  rw [hsimp, integral_const_mul, integral_abs_mul_exp_neg_half_sq]
  field_simp [hspos.ne']

lemma integrable_kernel_y {n : ℕ} {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (fun y : ℝ => kernel n w t y) volume := by
  set s := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hgauss_base : Integrable (fun u : ℝ => Real.exp (-(1 / (4 * (1 - t ^ 2))) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have hgauss : Integrable (fun y : ℝ => (2 * t ^ n / s ^ 2) *
      Real.exp (-(1 / (4 * (1 - t ^ 2))) * (y - t * w) ^ 2)) volume := by
    have hshift : Integrable (fun y : ℝ => Real.exp (-(1 / (4 * (1 - t ^ 2))) * (y - t * w) ^ 2)) volume :=
      ((MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) (t * w)).integrable_comp_emb
        (MeasurableEquiv.subRight (t * w)).measurableEmbedding).mpr hgauss_base
    exact hshift.const_mul _
  refine hgauss.mono' (by unfold kernel; measurability : Measurable (fun y : ℝ => kernel n w t y)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs]
  dsimp [kernel]
  have hsdef : Real.sqrt (1 - t ^ 2) = s := rfl
  rw [hsdef, abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos ht0 n),
    abs_of_pos (pow_pos hspos 3), abs_of_pos (Real.exp_pos _)]
  set z : ℝ := (y - t * w) / (2 * s)
  have hz_abs : |y - t * w| = 2 * s * |z| := by
    dsimp [z]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
    field_simp [hspos.ne']
  have hz_sq : z ^ 2 = (y - t * w) ^ 2 / (4 * (1 - t ^ 2)) := by
    dsimp [z]
    rw [div_pow, mul_pow, hs2]
    ring
  have hlin_exp : |z| ≤ Real.exp (z ^ 2) := by
    have h1 : |z| ≤ z ^ 2 + 1 := by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]; nlinarith [sq_nonneg (z - 1)]
      · rw [abs_of_neg hz]; nlinarith [sq_nonneg (z + 1)]
    exact h1.trans (Real.add_one_le_exp (z ^ 2))
  have hexp_split : Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2))) =
      Real.exp (-(z ^ 2)) * Real.exp (-(1 / (4 * (1 - t ^ 2))) * (y - t * w) ^ 2) := by
    rw [← Real.exp_add, hz_sq]
    congr 1
    field_simp [h1t.ne']
    ring
  have hze : |z| * Real.exp (-(z ^ 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hlin_exp
  rw [hz_abs, hexp_split]
  have hrearr : t ^ n * (2 * s * |z|) / s ^ 3 *
      (Real.exp (-(z ^ 2)) * Real.exp (-(1 / (4 * (1 - t ^ 2))) * (y - t * w) ^ 2)) =
      (2 * t ^ n / s ^ 2) * (|z| * Real.exp (-(z ^ 2))) *
      Real.exp (-(1 / (4 * (1 - t ^ 2))) * (y - t * w) ^ 2) := by
    field_simp [hspos.ne']
  rw [hrearr]
  have hstep : (2 * t ^ n / s ^ 2) * (|z| * Real.exp (-(z ^ 2))) ≤ 2 * t ^ n / s ^ 2 := by
    calc _ ≤ (2 * t ^ n / s ^ 2) * 1 := mul_le_mul_of_nonneg_left hze (by positivity)
      _ = 2 * t ^ n / s ^ 2 := mul_one _
  exact mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le

lemma integral_kernel_y {n : ℕ} {w t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ y : ℝ, kernel n w t y = 0 := by
  set s := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hch := Measure.integral_comp_mul_left (fun z : ℝ => kernel n w t (z + t * w)) s
  rw [abs_inv, abs_of_pos hspos, smul_eq_mul,
    integral_add_right_eq_self (fun y => kernel n w t y) (t * w)] at hch
  have hrhs : ∫ y : ℝ, kernel n w t y = s * ∫ x : ℝ, kernel n w t (s * x + t * w) := by
    rw [hch, mul_inv_cancel_left₀ hspos.ne']
  rw [hrhs]
  have hsimp : (fun x : ℝ => kernel n w t (s * x + t * w)) =
      fun x => (t ^ n / s ^ 2) * (x * Real.exp (-x ^ 2 / 2)) := by
    ext x
    dsimp [kernel]
    have hsdef : Real.sqrt (1 - t ^ 2) = s := rfl
    have h1 : s * x + t * w - t * w = x * s := by ring
    have h2 : -(x * s) ^ 2 / (2 * (1 - t ^ 2)) = -x ^ 2 / 2 := by
      have : (x * s) ^ 2 = s ^ 2 * x ^ 2 := by ring
      rw [this, hs2]
      field_simp [h1t.ne']
    rw [hsdef, h1, h2]
    field_simp [hspos.ne']
  rw [hsimp, integral_const_mul, integral_mul_exp_neg_half_sq, mul_zero, mul_zero]

lemma integrableOn_Ioo_inv_sqrt_one_sub :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t)) (Ioo (0 : ℝ) 1) volume := by
  have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hcomp : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using (hrpow.comp_sub_left (1 : ℝ)).symm
  have hIoo : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) volume :=
    hcomp.1.mono_set Ioo_subset_Ioc_self
  refine hIoo.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  dsimp only
  rw [Real.rpow_neg h1t, ← Real.sqrt_eq_rpow, one_div]

lemma integrableOn_Ioo_div_sqrt :
    IntegrableOn (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) (Ioo 0 1) volume := by
  refine integrableOn_Ioo_inv_sqrt_one_sub.mono'
    (by measurability : Measurable (fun t : ℝ => t / Real.sqrt (1 - t ^ 2))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hsq : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1.le (Real.sqrt_nonneg _))]
  calc t / Real.sqrt (1 - t ^ 2)
      ≤ 1 / Real.sqrt (1 - t ^ 2) := div_le_div_of_nonneg_right ht.2.le (Real.sqrt_nonneg _)
    _ ≤ 1 / Real.sqrt (1 - t) := one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1t) hsq

lemma integrable_kernel_prod {n : ℕ} (hn : 1 ≤ n) {w tStar : ℝ} (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) :
    Integrable (fun p : ℝ × ℝ => kernel n w p.1 p.2)
      ((volume.restrict (Ioo tStar 1)).prod volume) := by
  rw [integrable_prod_iff]
  · refine ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
      exact integrable_kernel_y (lt_of_le_of_lt ht0 ht.1) ht.2
    · have hdom : IntegrableOn (fun t : ℝ => 2 * (t / Real.sqrt (1 - t ^ 2))) (Ioo tStar 1) volume :=
        IntegrableOn.mono_set (integrableOn_Ioo_div_sqrt.const_mul 2) (Ioo_subset_Ioo_left ht0)
      refine hdom.mono' ?_ ?_
      · have hmeas : AEStronglyMeasurable (fun t : ℝ => 2 * t ^ n / Real.sqrt (1 - t ^ 2))
            (volume.restrict (Ioo tStar 1)) :=
          (by measurability : Measurable (fun t : ℝ => 2 * t ^ n / Real.sqrt (1 - t ^ 2))).aestronglyMeasurable
        refine hmeas.congr ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
        exact (integral_abs_kernel (lt_of_le_of_lt ht0 ht.1) ht.2).symm
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
        have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [Real.norm_eq_abs]
        rw [integral_abs_kernel htpos ht.2]
        have hpow : t ^ n ≤ t := by
          have : t ^ n ≤ t ^ 1 := pow_le_pow_of_le_one htpos.le ht.2.le hn
          simpa using this
        have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [htpos, ht.2])
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hspos.le) (by norm_num)
  · have hmeas : Measurable (fun p : ℝ × ℝ => kernel n w p.1 p.2) := by
      unfold kernel
      fun_prop
    exact hmeas.aestronglyMeasurable

/-! ### Exact sign of `K(y)` via substitution `u(t) = (t - t₀) / √(1 - t²)` -/

noncomputable def K (n : ℕ) (w tStar y : ℝ) : ℝ :=
  w * ∫ t in Ioo tStar 1, kernel n w t y

noncomputable def tInv (t₀ u : ℝ) : ℝ :=
  (t₀ + u * Real.sqrt (1 - t₀ ^ 2 + u ^ 2)) / (1 + u ^ 2)

lemma K_nonneg_of_ge {n : ℕ} {w tStar y : ℝ} (hw : 0 < w) (ht0 : 0 ≤ tStar) (hy : w ≤ y) :
    0 ≤ K n w tStar y := by
  unfold K
  refine mul_nonneg hw.le (setIntegral_nonneg measurableSet_Ioo fun t ht => ?_)
  unfold kernel
  have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [htpos, ht.2]
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg htpos.le n) (by nlinarith [ht.2]))
    (pow_nonneg (Real.sqrt_nonneg _) 3)) (Real.exp_pos _).le

lemma K_nonpos_of_le {n : ℕ} {w tStar y : ℝ} (hw : 0 < w) (ht0 : 0 ≤ tStar) (hy : y ≤ tStar * w) :
    K n w tStar y ≤ 0 := by
  unfold K
  refine mul_nonpos_of_nonneg_of_nonpos hw.le (setIntegral_nonpos measurableSet_Ioo fun t ht => ?_)
  unfold kernel
  have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [htpos, ht.2]
  have hsub : y - t * w ≤ 0 := by nlinarith [ht.1]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg htpos.le n) hsub)
    (pow_nonneg (Real.sqrt_nonneg _) 3)

lemma integrableOn_kernel_of_lt {n : ℕ} {w tStar y : ℝ}
    (hw : 0 < w) (ht0 : 0 ≤ tStar) (hy : y < w) :
    IntegrableOn (fun t : ℝ => kernel n w t y) (Ioo tStar 1) volume := by
  let δ : ℝ := w - y
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcont : ContinuousOn (fun t : ℝ => kernel n w t y) (Ioo tStar 1) := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [lt_of_le_of_lt ht0 ht.1, ht.2]
    have hsne : (Real.sqrt (1 - t ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sqrt_pos.mpr h1t).ne'
    unfold kernel
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := positivity)
  have hbdd : ∃ C : ℝ, ∀ t ∈ Ioo tStar 1, |kernel n w t y| ≤ C := by
    by_cases hts1 : tStar < 1
    · let tMid : ℝ := (1 + max tStar (y / w)) / 2
      have hyw : y / w < 1 := (div_lt_one hw).mpr hy
      have hmax_lt : max tStar (y / w) < 1 := max_lt hts1 hyw
      have htMid_lt : tMid < 1 := by dsimp [tMid]; linarith
      have htMid_ge : tStar ≤ tMid := by dsimp [tMid]; linarith [le_max_left tStar (y / w)]
      have htMid_gt_yw : y / w < tMid := by dsimp [tMid]; linarith [le_max_right tStar (y / w)]
      have hcont_left : ContinuousOn (fun t : ℝ => |kernel n w t y|) (Icc tStar tMid) := by
        intro t ht
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht.1, ht.2, htMid_lt]
        have hsne : (Real.sqrt (1 - t ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sqrt_pos.mpr h1t).ne'
        unfold kernel
        refine ContinuousAt.continuousWithinAt ?_
        fun_prop (disch := positivity)
      obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_left
      let d0 : ℝ := tMid * w - y
      have hd0 : 0 < d0 := by
        dsimp [d0]
        have := (div_lt_iff₀ hw).mp htMid_gt_yw
        linarith
      let C2 : ℝ := (|y| + w) * (8 / d0 ^ 4)
      refine ⟨max C1 C2, fun t ht => ?_⟩
      by_cases htle : t ≤ tMid
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC1 t ⟨ht.1.le, htle⟩) (le_max_left _ _)
      · have htgt : tMid < t := not_le.mp htle
        have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [htpos, ht.2]
        have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
        have hytw : d0 ≤ -(y - t * w) := by dsimp [d0]; nlinarith
        have habs_ytw : |y - t * w| ≤ |y| + w := by
          have h1 : |y - t * w| ≤ |y| + |t * w| := abs_sub _ _
          have h2 : |t * w| ≤ w := by
            rw [abs_mul, abs_of_pos htpos, abs_of_pos hw]
            nlinarith [ht.2]
          linarith
        have hz : d0 ^ 2 / (2 * (1 - t ^ 2)) ≤ (y - t * w) ^ 2 / (2 * (1 - t ^ 2)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        set z := d0 ^ 2 / (2 * (1 - t ^ 2))
        have hz_pos : 0 < z := by positivity
        have hexp_bound : Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2))) ≤ 2 / z ^ 2 := by
          have h1 : Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2))) ≤ Real.exp (-z) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_div]
            linarith [hz]
          have h2 : z ^ 2 / 2 ≤ Real.exp z := by
            have hsum := Real.sum_le_exp_of_nonneg hz_pos.le 3
            simp [Finset.sum_range_succ, Nat.factorial] at hsum
            linarith
          have h3 : Real.exp (-z) ≤ 2 / z ^ 2 := by
            rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hz_pos)]
            have h4 : (Real.exp z)⁻¹ * z ^ 2 ≤ (Real.exp z)⁻¹ * (2 * Real.exp z) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.exp_pos z).le)
            have h4eq : (Real.exp z)⁻¹ * (2 * Real.exp z) = 2 := by
              field_simp [(Real.exp_pos z).ne']
            linarith
          exact h1.trans h3
        have hpow_le : t ^ n ≤ 1 := pow_le_one₀ htpos.le ht.2.le
        have hs3 : 1 / (Real.sqrt (1 - t ^ 2)) ^ 3 * (2 / z ^ 2) ≤ 8 / d0 ^ 4 := by
          have hsq_s : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
          have hs_le1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; nlinarith [htpos]
          have heq_z : 2 / z ^ 2 = 8 * (1 - t ^ 2) ^ 2 / d0 ^ 4 := by
            dsimp [z]; field_simp [h1t.ne', hd0.ne']; ring
          rw [heq_z]
          have hsimp : 1 / Real.sqrt (1 - t ^ 2) ^ 3 * (8 * (1 - t ^ 2) ^ 2 / d0 ^ 4) =
              8 * Real.sqrt (1 - t ^ 2) / d0 ^ 4 := by
            have hpow4 : (1 - t ^ 2) ^ 2 = Real.sqrt (1 - t ^ 2) ^ 4 := by
              calc (1 - t ^ 2) ^ 2 = (Real.sqrt (1 - t ^ 2) ^ 2) ^ 2 := by rw [hsq_s]
                _ = Real.sqrt (1 - t ^ 2) ^ 4 := by ring
            rw [hpow4]; field_simp [hspos.ne', hd0.ne']
          rw [hsimp]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hk_le : |kernel n w t y| ≤ C2 := by
          unfold kernel
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos htpos n),
            abs_of_pos (pow_pos hspos 3), abs_of_pos (Real.exp_pos _)]
          have h1 : t ^ n * |y - t * w| / Real.sqrt (1 - t ^ 2) ^ 3 *
                Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2))) ≤
              1 * (|y| + w) * (1 / Real.sqrt (1 - t ^ 2) ^ 3 * (2 / z ^ 2)) := by
            have hnum : t ^ n * |y - t * w| ≤ 1 * (|y| + w) :=
              mul_le_mul hpow_le habs_ytw (abs_nonneg _) (by norm_num)
            have hfrac : t ^ n * |y - t * w| / Real.sqrt (1 - t ^ 2) ^ 3 ≤
                1 * (|y| + w) / Real.sqrt (1 - t ^ 2) ^ 3 :=
              div_le_div_of_nonneg_right hnum (by positivity)
            calc _ ≤ (1 * (|y| + w) / Real.sqrt (1 - t ^ 2) ^ 3) * (2 / z ^ 2) :=
                  mul_le_mul hfrac hexp_bound (Real.exp_pos _).le (by positivity)
              _ = 1 * (|y| + w) * (1 / Real.sqrt (1 - t ^ 2) ^ 3 * (2 / z ^ 2)) := by ring
          have h2 : 1 * (|y| + w) * (1 / Real.sqrt (1 - t ^ 2) ^ 3 * (2 / z ^ 2)) ≤ C2 := by
            dsimp [C2]
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hs3 (by positivity)
          exact h1.trans h2
        exact le_trans hk_le (le_max_right _ _)
    · refine ⟨0, fun t ht => ?_⟩
      exfalso; linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := hbdd
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
  simpa [Real.norm_eq_abs] using hC t ht

noncomputable def uMap (t₀ t : ℝ) : ℝ :=
  (t - t₀) / Real.sqrt (1 - t ^ 2)

lemma hasDerivAt_uMap {t₀ t : ℝ} (ht1 : t ^ 2 < 1) :
    HasDerivAt (uMap t₀) ((1 - t * t₀) / (Real.sqrt (1 - t ^ 2)) ^ 3) t := by
  have h1t : 0 < 1 - t ^ 2 := by linarith
  have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hnum : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hden : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).sub hp).congr_deriv (by ring)
    exact (hsub.sqrt h1t.ne').congr_deriv (by field_simp [hspos.ne'])
  exact (hnum.div hden hspos.ne').congr_deriv (by
    have hs3 : Real.sqrt (1 - t ^ 2) ^ 3 = Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) := by
      rw [pow_succ, hs2]; ring
    rw [hs3, hs2]
    field_simp [hspos.ne', h1t.ne']
    nlinarith [hs2, sq (Real.sqrt (1 - t ^ 2))])

lemma sqrt_one_sub_sq_add_uMap_sq {t₀ t : ℝ} (ht0 : 0 ≤ t₀) (ht01 : t₀ < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    Real.sqrt (1 - t₀ ^ 2 + (uMap t₀ t) ^ 2) = (1 - t * t₀) / Real.sqrt (1 - t ^ 2) := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  have hnum_nn : 0 ≤ 1 - t * t₀ := by nlinarith
  have heq : 1 - t₀ ^ 2 + (uMap t₀ t) ^ 2 = ((1 - t * t₀) / Real.sqrt (1 - t ^ 2)) ^ 2 := by
    dsimp [uMap]
    rw [div_pow, div_pow, hs2]
    field_simp [h1t.ne']
    ring
  rw [heq, Real.sqrt_sq (div_nonneg hnum_nn hspos.le)]

lemma tInv_uMap {t₀ t : ℝ} (ht0 : 0 ≤ t₀) (ht01 : t₀ < 1) (ht : 0 ≤ t) (ht1 : t < 1) :
    tInv t₀ (uMap t₀ t) = t := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  unfold tInv
  rw [sqrt_one_sub_sq_add_uMap_sq ht0 ht01 ht ht1]
  unfold uMap
  have hden_pos : 0 < 1 - 2 * t * t₀ + t₀ ^ 2 := by
    have h1 : 1 - 2 * t * t₀ + t₀ ^ 2 = (t - t₀) ^ 2 + (1 - t ^ 2) := by ring
    linarith [sq_nonneg (t - t₀)]
  have hden1 : 1 + ((t - t₀) / Real.sqrt (1 - t ^ 2)) ^ 2 =
      (1 - 2 * t * t₀ + t₀ ^ 2) / (1 - t ^ 2) := by
    rw [div_pow, hs2]
    field_simp [h1t.ne']
    ring
  have hnum1 : t₀ + (t - t₀) / Real.sqrt (1 - t ^ 2) * ((1 - t * t₀) / Real.sqrt (1 - t ^ 2)) =
      t * (1 - 2 * t * t₀ + t₀ ^ 2) / (1 - t ^ 2) := by
    have hmul : (t - t₀) / Real.sqrt (1 - t ^ 2) * ((1 - t * t₀) / Real.sqrt (1 - t ^ 2)) =
        (t - t₀) * (1 - t * t₀) / (1 - t ^ 2) := by
      rw [div_mul_div_comm, ← sq, hs2]
    rw [hmul]
    field_simp [h1t.ne']
    ring
  rw [hnum1, hden1, div_div_div_cancel_right₀ h1t.ne', mul_div_cancel_right₀ _ hden_pos.ne']

lemma K_nonpos_of_between {n : ℕ} {w tStar y : ℝ}
    (hw : 0 < w) (ht0 : 0 ≤ tStar) (hy1 : tStar * w < y) (hy2 : y < w) :
    K n w tStar y ≤ 0 := by
  let t₀ : ℝ := y / w
  have ht₀_gt : tStar < t₀ := by dsimp [t₀]; exact (lt_div_iff₀ hw).mpr hy1
  have ht₀_lt : t₀ < 1 := by dsimp [t₀]; exact (div_lt_one hw).mpr hy2
  have ht₀_pos : 0 < t₀ := lt_of_le_of_lt ht0 ht₀_gt
  have htStar_lt : tStar < 1 := lt_trans ht₀_gt ht₀_lt
  have h1tStar : 0 < 1 - tStar ^ 2 := by nlinarith
  let uStar : ℝ := uMap t₀ tStar
  have huStar_neg : uStar < 0 := by
    dsimp [uStar, uMap]
    exact div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr h1tStar)
  have hneg_uStar_le : -uStar ≤ t₀ := by
    dsimp [uStar, uMap]
    have hspos : 0 < Real.sqrt (1 - tStar ^ 2) := Real.sqrt_pos.mpr h1tStar
    rw [← neg_div, div_le_iff₀ hspos]
    have hsq : (-(tStar - t₀)) ^ 2 ≤ (t₀ * Real.sqrt (1 - tStar ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1tStar.le]
      have hfac : (t₀ * Real.sqrt (1 - tStar ^ 2)) ^ 2 - (-(tStar - t₀)) ^ 2 =
          tStar * (2 * t₀ - tStar - tStar * t₀ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt h1tStar.le]; ring
      have hmid : 0 ≤ 2 * t₀ - tStar - tStar * t₀ ^ 2 := by
        have h1 : tStar * t₀ ^ 2 ≤ t₀ := by nlinarith [ht₀_lt]
        linarith
      nlinarith [mul_nonneg ht0 hmid, Real.sq_sqrt h1tStar.le]
    nlinarith [mul_nonneg ht₀_pos.le hspos.le]
  let f : ℝ → ℝ := fun u =>
    -w ^ 2 * ((tInv t₀ u) ^ n / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * u * Real.exp (-w ^ 2 * u ^ 2 / 2))
  have hf_cont : Continuous f := by
    have hpos : ∀ u : ℝ, 0 < 1 - t₀ ^ 2 + u ^ 2 := fun u => by nlinarith [sq_nonneg u]
    have hsqrt_cont : Continuous (fun u : ℝ => Real.sqrt (1 - t₀ ^ 2 + u ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    have htinv_cont : Continuous (fun u : ℝ => tInv t₀ u) := by
      unfold tInv
      exact (continuous_const.add (continuous_id.mul hsqrt_cont)).div
        (continuous_const.add (continuous_pow 2)) (fun u => by positivity)
    unfold f
    exact continuous_const.mul
      ((((htinv_cont.pow n).div hsqrt_cont (fun u => (Real.sqrt_pos.mpr (hpos u)).ne')).mul
        continuous_id).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).div_const 2)))
  have hf_comp : ∀ t ∈ Icc tStar 1, t < 1 →
      f (uMap t₀ t) * ((1 - t * t₀) / (Real.sqrt (1 - t ^ 2)) ^ 3) = w * kernel n w t y := by
    intro t ht htlt
    have ht_nn : 0 ≤ t := le_trans ht0 ht.1
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
    have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    have h1tt0 : 0 < 1 - t * t₀ := by nlinarith
    dsimp [f]
    rw [tInv_uMap ht₀_pos.le ht₀_lt ht_nn htlt, sqrt_one_sub_sq_add_uMap_sq ht₀_pos.le ht₀_lt ht_nn htlt]
    unfold uMap kernel
    have hy_eq : y = t₀ * w := by dsimp [t₀]; field_simp [hw.ne']
    have hexp_eq : -w ^ 2 * ((t - t₀) / Real.sqrt (1 - t ^ 2)) ^ 2 / 2 =
        -(y - t * w) ^ 2 / (2 * (1 - t ^ 2)) := by
      rw [div_pow, hs2, hy_eq]
      field_simp [h1t.ne']
      ring
    rw [hexp_eq, hy_eq]
    field_simp [hspos.ne', h1tt0.ne']
    ring
  have hpart_le : ∀ b : ℝ, t₀ < b → b < 1 → -uStar ≤ uMap t₀ b →
      w * ∫ t in tStar..b, kernel n w t y ≤ 0 := by
    intro b hb0 hb1 hub
    have hts_le_b : tStar ≤ b := le_trans ht₀_gt.le hb0.le
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := tStar) (b := b) (f := uMap t₀)
      (f' := fun t => (1 - t * t₀) / (Real.sqrt (1 - t ^ 2)) ^ 3) (g := f)
      (fun t ht => by
        rw [Set.uIcc_of_le hts_le_b] at ht
        exact hasDerivAt_uMap (by nlinarith [ht0, ht.1, ht.2, hb1]))
      (by
        rw [Set.uIcc_of_le hts_le_b]
        intro t ht
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht.1, ht.2, hb1]
        have hsne : (Real.sqrt (1 - t ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.sqrt_pos.mpr h1t).ne'
        refine ContinuousAt.continuousWithinAt ?_
        fun_prop (disch := positivity))
      hf_cont
    have hlhs : w * ∫ t in tStar..b, kernel n w t y = ∫ u in uStar..(uMap t₀ b), f u := by
      rw [← intervalIntegral.integral_const_mul, ← hsub]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hts_le_b] at ht
      exact (hf_comp t ⟨ht.1, ht.2.trans hb1.le⟩ (lt_of_le_of_lt ht.2 hb1)).symm
    rw [hlhs]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable uStar 0) (hf_cont.intervalIntegrable 0 (-uStar))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable uStar (-uStar)) (hf_cont.intervalIntegrable (-uStar) (uMap t₀ b))
    have htail : ∫ u in (-uStar)..(uMap t₀ b), f u ≤ 0 := by
      have hneg : 0 ≤ ∫ u in (-uStar)..(uMap t₀ b), -f u := by
        refine intervalIntegral.integral_nonneg hub fun u hu => ?_
        have hu_nn : 0 ≤ u := le_trans (by linarith) hu.1
        have h1u : 0 < 1 - t₀ ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
        have htinv_nn : 0 ≤ tInv t₀ u := by
          unfold tInv
          exact div_nonneg (add_nonneg ht₀_pos.le (mul_nonneg hu_nn (Real.sqrt_nonneg _))) (by positivity)
        dsimp [f]
        have hpos_rest : 0 ≤ (tInv t₀ u) ^ n / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * u *
            Real.exp (-w ^ 2 * u ^ 2 / 2) :=
          mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg htinv_nn n) (Real.sqrt_nonneg _)) hu_nn)
            (Real.exp_pos _).le
        have hmul_nn := mul_nonneg (sq_nonneg w) hpos_rest
        linarith only [hmul_nn]
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    have hpair : (∫ u in uStar..0, f u) + (∫ u in (0 : ℝ)..(-uStar), f u) ≤ 0 := by
      have hneg_comp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -uStar) (f := f)
      rw [neg_zero, neg_neg] at hneg_comp
      have h1_int : IntervalIntegrable (fun u : ℝ => f (-u)) volume 0 (-uStar) :=
        (hf_cont.comp continuous_neg).intervalIntegrable 0 (-uStar)
      have h2_int : IntervalIntegrable f volume 0 (-uStar) :=
        hf_cont.intervalIntegrable 0 (-uStar)
      rw [← hneg_comp, ← intervalIntegral.integral_add h1_int h2_int]
      have hneg : 0 ≤ ∫ u in (0 : ℝ)..(-uStar), -(f (-u) + f u) := by
        refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
        have hu_nn : 0 ≤ u := hu.1
        have hu_le : u ≤ t₀ := le_trans hu.2 hneg_uStar_le
        have h1u : 0 < 1 - t₀ ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
        have ht_neg_nn : 0 ≤ tInv t₀ (-u) := by
          unfold tInv
          refine div_nonneg ?_ (by positivity)
          have hsq : (u * Real.sqrt (1 - t₀ ^ 2 + u ^ 2)) ^ 2 ≤ t₀ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h1u.le]
            have h1 : u ^ 2 ≤ t₀ ^ 2 := by nlinarith
            have h2 : 1 - t₀ ^ 2 + u ^ 2 ≤ 1 := by linarith
            nlinarith [sq_nonneg u]
          have hle : u * Real.sqrt (1 - t₀ ^ 2 + u ^ 2) ≤ t₀ := by
            nlinarith [mul_nonneg hu_nn (Real.sqrt_nonneg (1 - t₀ ^ 2 + u ^ 2))]
          rw [neg_sq]
          linarith
        have ht_le : tInv t₀ (-u) ≤ tInv t₀ u := by
          unfold tInv
          rw [neg_sq]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg hu_nn (Real.sqrt_nonneg (1 - t₀ ^ 2 + u ^ 2))]
        have hpow_le : (tInv t₀ (-u)) ^ n ≤ (tInv t₀ u) ^ n := pow_le_pow_left₀ ht_neg_nn ht_le n
        dsimp [f]
        rw [neg_sq]
        have hcomb : -w ^ 2 * ((tInv t₀ (-u)) ^ n / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * -u *
              Real.exp (-w ^ 2 * u ^ 2 / 2)) +
            -w ^ 2 * ((tInv t₀ u) ^ n / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * u *
              Real.exp (-w ^ 2 * u ^ 2 / 2)) =
            -w ^ 2 * (((tInv t₀ u) ^ n - (tInv t₀ (-u)) ^ n) / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * u *
              Real.exp (-w ^ 2 * u ^ 2 / 2)) := by ring
        rw [hcomb]
        have hpos_rest : 0 ≤ ((tInv t₀ u) ^ n - (tInv t₀ (-u)) ^ n) / Real.sqrt (1 - t₀ ^ 2 + u ^ 2) * u *
            Real.exp (-w ^ 2 * u ^ 2 / 2) :=
          mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hpow_le) (Real.sqrt_nonneg _)) hu_nn)
            (Real.exp_pos _).le
        have hmul_nn := mul_nonneg (sq_nonneg w) hpos_rest
        linarith
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    linarith
  clear hf_comp hf_cont f
  let bSeq : ℕ → ℝ := fun k => 1 - (1 - t₀) / ((k + 2 : ℕ) : ℝ)
  have hb_mem : ∀ k : ℕ, t₀ < bSeq k ∧ bSeq k < 1 := by
    intro k
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hk
    have h1t0 : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
    have hdiv_pos : 0 < (1 - t₀) / ((k + 2 : ℕ) : ℝ) := div_pos h1t0 hk_pos
    have hdiv_lt : (1 - t₀) / ((k + 2 : ℕ) : ℝ) < 1 - t₀ := by
      rw [div_lt_iff₀ hk_pos]
      have h1lt : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hk
      calc 1 - t₀ = (1 - t₀) * 1 := (mul_one _).symm
        _ < (1 - t₀) * ((k + 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_left h1lt h1t0
    dsimp [bSeq]
    exact ⟨(sub_sub_cancel 1 t₀).symm.trans_lt (sub_lt_sub_left hdiv_lt 1), sub_lt_self 1 hdiv_pos⟩
  have hb_tend : Tendsto bSeq atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 - t₀) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hshift : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        hinv.comp (tendsto_add_atTop_nat 1)
      have hmul := hshift.const_mul (1 - t₀)
      convert hmul using 1
      · ext k; push_cast; ring
      · simp
    simpa [bSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hu_tend : Tendsto (fun k => uMap t₀ (bSeq k)) atTop atTop := by
    rw [tendsto_atTop]
    intro M
    have hden_tend : Tendsto (fun k => Real.sqrt (1 - (bSeq k) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => 1 - (bSeq k) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb_tend.pow 2)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
    have hnum_ge : ∀ k : ℕ, (1 - t₀) / 2 ≤ bSeq k - t₀ := by
      intro k
      have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      have hdiv : (1 - t₀) / ((k + 2 : ℕ) : ℝ) ≤ (1 - t₀) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hk
      dsimp [bSeq]
      linarith
    let δ : ℝ := (1 - t₀) / (2 * (max M 0 + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have hev := (Metric.tendsto_nhds.mp hden_tend δ hδ)
    filter_upwards [hev] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hk
    have hspos : 0 < Real.sqrt (1 - (bSeq k) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [ht₀_pos, (hb_mem k).1, (hb_mem k).2])
    dsimp [uMap]
    rw [le_div_iff₀ hspos]
    have h1 : max M 0 < max M 0 + 1 := by linarith
    have h2 : M ≤ max M 0 := le_max_left M 0
    have h3 : (max M 0 + 1) * Real.sqrt (1 - (bSeq k) ^ 2) < (1 - t₀) / 2 := by
      calc _ < (max M 0 + 1) * δ := mul_lt_mul_of_pos_left hk (by positivity)
        _ = (1 - t₀) / 2 := by dsimp [δ]; field_simp [(by positivity : (0 : ℝ) < max M 0 + 1).ne']
    nlinarith [hnum_ge k]
  have hint_k := integrableOn_kernel_of_lt (n := n) hw ht0 hy2
  have hint_tend : Tendsto (fun k => w * ∫ t in tStar..(bSeq k), kernel n w t y) atTop
      (𝓝 (K n w tStar y)) := by
    unfold K
    refine Tendsto.const_mul w ?_
    have hseq : ∀ k : ℕ, ∫ t in tStar..(bSeq k), kernel n w t y =
        ∫ t in Ioo tStar 1, Set.indicator (Ioc tStar (bSeq k)) (fun t => kernel n w t y) t := by
      intro k
      have hle : tStar ≤ bSeq k := le_trans ht₀_gt.le (hb_mem k).1.le
      have hset : Ioo tStar 1 ∩ Ioc tStar (bSeq k) = Ioc tStar (bSeq k) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun h => h.2, fun h => ⟨⟨h.1, lt_of_le_of_lt h.2 (hb_mem k).2⟩, h⟩⟩
      rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc, hset]
    simp_rw [hseq]
    refine tendsto_integral_of_dominated_convergence (fun t => |kernel n w t y|) ?_ hint_k.norm ?_ ?_
    · intro k
      exact hint_k.1.indicator measurableSet_Ioc
    · intro k
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t _ => ?_)
      by_cases ht1 : t ∈ Ioc tStar (bSeq k)
      · simp [ht1, Real.norm_eq_abs]
      · simp [ht1]
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
      have hev : ∀ᶠ k in atTop, t ≤ bSeq k :=
        (tendsto_order.mp hb_tend).1 t ht.2 |>.mono fun k hk => hk.le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have hmem : t ∈ Ioc tStar (bSeq k) := ⟨ht.1, hk⟩
      rw [Set.indicator_of_mem hmem]
  have hev_le : ∀ᶠ k in atTop, w * ∫ t in tStar..(bSeq k), kernel n w t y ≤ 0 := by
    filter_upwards [(tendsto_atTop.mp hu_tend) (-uStar)] with k hk
    exact hpart_le (bSeq k) (hb_mem k).1 (hb_mem k).2 hk
  exact le_of_tendsto hint_tend hev_le

lemma K_nonpos_of_lt {n : ℕ} {w tStar y : ℝ}
    (hw : 0 < w) (ht0 : 0 ≤ tStar) (hy : y < w) :
    K n w tStar y ≤ 0 := by
  by_cases hle : y ≤ tStar * w
  · exact K_nonpos_of_le hw ht0 hle
  · exact K_nonpos_of_between hw ht0 (not_le.mp hle) hy

/-! ### Exact upper tail integral and `L^1` norm of `K` -/

lemma integral_Ici_kernel_y {n : ℕ} {w t : ℝ} (hw : 0 < w) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ y in Ici w, kernel n w t y =
      t ^ n / Real.sqrt (1 - t ^ 2) * Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  let F : ℝ → ℝ := fun y =>
    -(t ^ n / Real.sqrt (1 - t ^ 2)) * Real.exp (-(y - t * w) ^ 2 / (2 * (1 - t ^ 2)))
  have hF_deriv : ∀ y ∈ Ioi w, HasDerivAt F (kernel n w t y) y := by
    intro y _
    have hinner : HasDerivAt (fun z : ℝ => -(z - t * w) ^ 2 / (2 * (1 - t ^ 2)))
        (-(y - t * w) / (1 - t ^ 2)) y := by
      have hp : HasDerivAt (fun z : ℝ => (z - t * w) ^ 2) (2 * (y - t * w)) y := by
        refine ((hasDerivAt_pow 2 (y - t * w)).comp y ((hasDerivAt_id y).sub_const (t * w))).congr_deriv ?_
        norm_num
      exact (hp.neg.div_const (2 * (1 - t ^ 2))).congr_deriv (by field_simp [h1t.ne'])
    exact (hinner.exp.const_mul (-(t ^ n / Real.sqrt (1 - t ^ 2)))).congr_deriv (by
      unfold kernel
      rw [show Real.sqrt (1 - t ^ 2) ^ 3 = Real.sqrt (1 - t ^ 2) * (1 - t ^ 2) by
        rw [pow_succ, hs2]; ring]
      field_simp [hspos.ne', h1t.ne'])
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have harg : Tendsto (fun y : ℝ => -(y - t * w) ^ 2 / (2 * (1 - t ^ 2))) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      refine Filter.eventually_atTop.mpr ⟨max (t * w + 1) (t * w + 2 * (1 - t ^ 2) * (|b| + 1)), fun y hy => ?_⟩
      have h1 : 1 ≤ y - t * w := by linarith [le_max_left (t * w + 1) (t * w + 2 * (1 - t ^ 2) * (|b| + 1))]
      have h2 : 2 * (1 - t ^ 2) * (|b| + 1) ≤ y - t * w := by
        linarith [le_max_right (t * w + 1) (t * w + 2 * (1 - t ^ 2) * (|b| + 1))]
      have hsq : y - t * w ≤ (y - t * w) ^ 2 := by nlinarith
      have hdiv : |b| + 1 ≤ (y - t * w) ^ 2 / (2 * (1 - t ^ 2)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hb : -|b| ≤ b := neg_abs_le b
      have hneg : -(y - t * w) ^ 2 / (2 * (1 - t ^ 2)) = -((y - t * w) ^ 2 / (2 * (1 - t ^ 2))) := by ring
      linarith
    simpa [F] using (Real.tendsto_exp_atBot.comp harg).const_mul (-(t ^ n / Real.sqrt (1 - t ^ 2)))
  have hF_cont : Continuous F := by unfold F; fun_prop
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg (g := F) (g' := fun y => kernel n w t y)
    (a := w) (l := 0) hF_cont.continuousWithinAt hF_deriv
    (fun y hy => by
      unfold kernel
      exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht0.le n) (by nlinarith [hy.out]))
        (pow_nonneg hspos.le 3)) (Real.exp_pos _).le)
    hF_tend
  rw [hftc]
  dsimp [F]
  have hexp_eq : -(w - t * w) ^ 2 / (2 * (1 - t ^ 2)) = -w ^ 2 * (1 - t) / (2 * (1 + t)) := by
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfac]
    field_simp [h1pt.ne', h1mt.ne']
  rw [hexp_eq]
  ring

lemma integral_Ici_K_le {n : ℕ} (hn : 1 ≤ n) {w tStar : ℝ}
    (hw : 0 < w) (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) :
    ∫ y in Ici w, K n w tStar y ≤ 4 * Real.sqrt Real.pi := by
  have hprod_all := integrable_kernel_prod (w := w) hn ht0 ht1
  have hprod_sub : Integrable (fun p : ℝ × ℝ => kernel n w p.1 p.2)
      ((volume.restrict (Ioo tStar 1)).prod (volume.restrict (Ici w))) :=
    hprod_all.mono_measure (Measure.prod_mono (le_refl _) Measure.restrict_le_self)
  have hfub : ∫ y in Ici w, K n w tStar y =
      w * ∫ t in Ioo tStar 1, ∫ y in Ici w, kernel n w t y := by
    unfold K
    rw [integral_const_mul, ← integral_integral_swap hprod_sub]
  rw [hfub]
  have hcongr : ∫ t in Ioo tStar 1, ∫ y in Ici w, kernel n w t y =
      ∫ t in Ioo tStar 1, t ^ n / Real.sqrt (1 - t ^ 2) *
        Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact integral_Ici_kernel_y hw (lt_of_le_of_lt ht0 ht.1) ht.2
  rw [hcongr]
  let G : ℝ → ℝ := fun t => (w / Real.sqrt (1 - t)) * Real.exp (-w ^ 2 * (1 - t) / 4)
  have hG_int_bound : ∀ b : ℝ, 0 < b → b < 1 → ∫ t in (0 : ℝ)..b, G t ≤ 4 * Real.sqrt Real.pi := by
    intro b hb0 hb1
    let v : ℝ → ℝ := fun t => w * Real.sqrt (1 - t)
    let v' : ℝ → ℝ := fun t => -w / (2 * Real.sqrt (1 - t))
    have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt v (v' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hb0.le] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      exact ((hsub.sqrt h1t.ne').const_mul w).congr_deriv (by
        dsimp [v']
        field_simp [(Real.sqrt_pos.mpr h1t).ne'])
    have hv'_cont : ContinuousOn v' (Set.uIcc (0 : ℝ) b) := by
      rw [Set.uIcc_of_le hb0.le]
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hsne : 2 * Real.sqrt (1 - t) ≠ 0 := by positivity
      dsimp [v']
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := positivity)
    have hg_cont : Continuous (fun u : ℝ => -2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by fun_prop
    have hcomp := intervalIntegral.integral_comp_mul_deriv hv_deriv hv'_cont hg_cont
    have hlhs : ∫ t in (0 : ℝ)..b, G t =
        ∫ t in (0 : ℝ)..b, (-2 * Real.exp (-(1 / 4 : ℝ) * (v t) ^ 2)) * v' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb0.le] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hspos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
      dsimp [G, v, v']
      rw [mul_pow, Real.sq_sqrt h1t.le]
      have hexp : -(1 / 4 : ℝ) * (w ^ 2 * (1 - t)) = -w ^ 2 * (1 - t) / 4 := by ring
      rw [hexp]
      field_simp [hspos.ne']
    simp only [Function.comp_def] at hcomp
    rw [hlhs, hcomp]
    have hv0 : v 0 = w := by dsimp [v]; simp
    have hvb_le : v b ≤ w := by
      dsimp [v]
      have h1 : Real.sqrt (1 - b) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      nlinarith
    rw [hv0, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm (v b) w]
    have hsimp : -2 * -(∫ u in (v b)..w, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) =
        2 * ∫ u in (v b)..w, Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by ring
    rw [hsimp]
    have hle_R : ∫ u in (v b)..w, Real.exp (-(1 / 4 : ℝ) * u ^ 2) ≤
        ∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
      rw [intervalIntegral.integral_of_le hvb_le]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num))
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hgauss : ∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) = 2 * Real.sqrt Real.pi := by
      have hg := integral_gaussian (1 / 4 : ℝ)
      rw [hg]
      have hdiv : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
      rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    linarith
  have hG_int_Ioo : IntegrableOn G (Ioo (0 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => w / Real.sqrt (1 - t)) (Ioo 0 1) volume := by
      have h1 : IntegrableOn (fun t : ℝ => w * (1 / Real.sqrt (1 - t))) (Ioo 0 1) volume :=
        integrableOn_Ioo_inv_sqrt_one_sub.const_mul w
      have heq : (fun t : ℝ => w / Real.sqrt (1 - t)) = fun t : ℝ => w * (1 / Real.sqrt (1 - t)) := by
        ext t; ring
      rwa [heq]
    refine hdom.mono' (by unfold G; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hGnn : 0 ≤ G t := mul_nonneg (div_nonneg hw.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hGnn]
    have hexp_le : Real.exp (-w ^ 2 * (1 - t) / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ w ^ 2 * (1 - t) / 4 := by positivity
      linarith
    dsimp [G]
    calc _ ≤ (w / Real.sqrt (1 - t)) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hw.le (Real.sqrt_nonneg _))
      _ = w / Real.sqrt (1 - t) := mul_one _
  have hG_total : ∫ t in Ioo (0 : ℝ) 1, G t ≤ 4 * Real.sqrt Real.pi := by
    let bSeq : ℕ → ℝ := fun k => 1 - 1 / ((k + 2 : ℕ) : ℝ)
    have hb_mem : ∀ k : ℕ, 0 < bSeq k ∧ bSeq k < 1 := by
      intro k
      have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      dsimp [bSeq]
      have h1 : 0 < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      have h2 : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
      exact ⟨by linarith, by linarith⟩
    have hb_tend : Tendsto bSeq atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        convert h1 using 1; ext k; push_cast; ring
      simpa [bSeq] using tendsto_const_nhds.sub h2
    have htend : Tendsto (fun k => ∫ t in (0 : ℝ)..(bSeq k), G t) atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, G t)) := by
      have hseq : ∀ k : ℕ, ∫ t in (0 : ℝ)..(bSeq k), G t =
          ∫ t in Ioo (0 : ℝ) 1, Set.indicator (Ioc 0 (bSeq k)) G t := by
        intro k
        have hset : Ioo (0 : ℝ) 1 ∩ Ioc 0 (bSeq k) = Ioc 0 (bSeq k) := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
          exact ⟨fun h => h.2, fun h => ⟨⟨h.1, lt_of_le_of_lt h.2 (hb_mem k).2⟩, h⟩⟩
        rw [intervalIntegral.integral_of_le (hb_mem k).1.le, setIntegral_indicator measurableSet_Ioc, hset]
      simp_rw [hseq]
      refine tendsto_integral_of_dominated_convergence (fun t => |G t|) ?_ hG_int_Ioo.norm ?_ ?_
      · intro k; exact hG_int_Ioo.1.indicator measurableSet_Ioc
      · intro k
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t _ => ?_)
        by_cases ht1 : t ∈ Ioc 0 (bSeq k)
        · simp [ht1, Real.norm_eq_abs]
        · simp [ht1]
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
        have hev : ∀ᶠ k in atTop, t ≤ bSeq k :=
          (tendsto_order.mp hb_tend).1 t ht.2 |>.mono fun k hk => hk.le
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        have hmem : t ∈ Ioc (0 : ℝ) (bSeq k) := ⟨ht.1, hk⟩
        rw [Set.indicator_of_mem hmem]
    exact le_of_tendsto htend (Eventually.of_forall fun k => hG_int_bound (bSeq k) (hb_mem k).1 (hb_mem k).2)
  have hle_G : w * ∫ t in Ioo tStar 1, t ^ n / Real.sqrt (1 - t ^ 2) *
      Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))) ≤ ∫ t in Ioo (0 : ℝ) 1, G t := by
    rw [← integral_const_mul]
    have hsub : Ioo tStar 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ht0
    have h1 : ∫ t in Ioo tStar 1, w * (t ^ n / Real.sqrt (1 - t ^ 2) *
          Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t)))) ≤ ∫ t in Ioo tStar 1, G t := by
      have hint_lhs : IntegrableOn (fun t => w * (t ^ n / Real.sqrt (1 - t ^ 2) *
          Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))))) (Ioo tStar 1) volume := by
        have h1' : IntegrableOn (fun t => ∫ y in Ici w, kernel n w t y) (Ioo tStar 1) volume :=
          hprod_sub.integral_prod_left
        have h1w : IntegrableOn (fun t => w * ∫ y in Ici w, kernel n w t y) (Ioo tStar 1) volume :=
          h1'.const_mul w
        refine h1w.congr_fun (fun t ht => ?_) measurableSet_Ioo
        dsimp only
        rw [integral_Ici_kernel_y hw (lt_of_le_of_lt ht0 ht.1) ht.2]
      refine setIntegral_mono_on hint_lhs (hG_int_Ioo.mono_set hsub) measurableSet_Ioo fun t ht => ?_
      have htpos : 0 < t := lt_of_le_of_lt ht0 ht.1
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [htpos, ht.2]
      have hsq_ge : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [htpos, ht.2])
      have hpow : t ^ n ≤ 1 := pow_le_one₀ htpos.le ht.2.le
      have hfrac : t ^ n / Real.sqrt (1 - t ^ 2) ≤ 1 / Real.sqrt (1 - t) := by
        calc t ^ n / Real.sqrt (1 - t ^ 2)
            ≤ 1 / Real.sqrt (1 - t ^ 2) := div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
          _ ≤ 1 / Real.sqrt (1 - t) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1t) hsq_ge
      have hexp : Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))) ≤ Real.exp (-w ^ 2 * (1 - t) / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hle2 : 2 * (1 + t) ≤ 4 := by linarith [ht.2]
        have hpos_num : 0 ≤ w ^ 2 * (1 - t) := by positivity
        have hdiv : w ^ 2 * (1 - t) / 4 ≤ w ^ 2 * (1 - t) / (2 * (1 + t)) :=
          div_le_div_of_nonneg_left hpos_num (by linarith) hle2
        have h1 : -w ^ 2 * (1 - t) / (2 * (1 + t)) = -(w ^ 2 * (1 - t) / (2 * (1 + t))) := by ring
        have h2 : -w ^ 2 * (1 - t) / 4 = -(w ^ 2 * (1 - t) / 4) := by ring
        linarith
      dsimp [G]
      calc w * (t ^ n / Real.sqrt (1 - t ^ 2) * Real.exp (-w ^ 2 * (1 - t) / (2 * (1 + t))))
          ≤ w * ((1 / Real.sqrt (1 - t)) * Real.exp (-w ^ 2 * (1 - t) / 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)) hw.le
        _ = w / Real.sqrt (1 - t) * Real.exp (-w ^ 2 * (1 - t) / 4) := by ring
    have h2 : ∫ t in Ioo tStar 1, G t ≤ ∫ t in Ioo (0 : ℝ) 1, G t :=
      setIntegral_mono_set hG_int_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t _ =>
          mul_nonneg (div_nonneg hw.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
        hsub.eventuallyLE
    exact h1.trans h2
  exact hle_G.trans hG_total

lemma integral_abs_K_le {n : ℕ} (hn : 1 ≤ n) {w tStar : ℝ}
    (hw : 0 < w) (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) :
    ∫ y : ℝ, |K n w tStar y| ≤ 8 * Real.sqrt Real.pi := by
  have hprod := integrable_kernel_prod (w := w) hn ht0 ht1
  have hK_int : Integrable (K n w tStar) volume := by
    unfold K
    exact hprod.integral_prod_right.const_mul w
  have hK_zero : ∫ y : ℝ, K n w tStar y = 0 := by
    unfold K
    rw [integral_const_mul, ← integral_integral_swap hprod]
    have hzero : ∫ t in Ioo tStar 1, ∫ y : ℝ, kernel n w t y = 0 := by
      have hcongr : ∫ t in Ioo tStar 1, ∫ y : ℝ, kernel n w t y = ∫ _t in Ioo tStar 1, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht =>
          integral_kernel_y (lt_of_le_of_lt ht0 ht.1) ht.2
      rw [hcongr]
      simp
    rw [hzero, mul_zero]
  have hsplit_K := integral_add_compl (s := Ici w) measurableSet_Ici hK_int
  have hsplit_abs := integral_add_compl (s := Ici w) measurableSet_Ici hK_int.abs
  have hcompl : (Ici w)ᶜ = Iio w := Set.compl_Ici
  rw [hcompl] at hsplit_K hsplit_abs
  have hpos_part : ∫ y in Ici w, |K n w tStar y| = ∫ y in Ici w, K n w tStar y :=
    setIntegral_congr_fun measurableSet_Ici fun y hy => abs_of_nonneg (K_nonneg_of_ge hw ht0 hy)
  have hneg_part : ∫ y in Iio w, |K n w tStar y| = -(∫ y in Iio w, K n w tStar y) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio fun y hy => abs_of_nonpos (K_nonpos_of_lt hw ht0 hy)
  have htotal : ∫ y : ℝ, |K n w tStar y| = 2 * ∫ y in Ici w, K n w tStar y := by
    linarith [hK_zero]
  rw [htotal]
  linarith [integral_Ici_K_le hn hw ht0 ht1]

/-! ### Main theorem for `w > 0` and full reduction -/

lemma main_pos {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    |w * ∫ t in (0 : ℝ)..1, ∫ x : ℝ,
        t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)| ≤
      8 * Real.sqrt Real.pi * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM 0)
  let S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | Integrable (inner g w t) volume}
  have houter_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
      t ^ n * ∫ x : ℝ, inner g w t x := by
    intro t _
    rw [← integral_const_mul]
    congr 1; ext x; unfold inner; ring
  by_cases hSne : S.Nonempty
  · let tStar : ℝ := sInf S
    have hbdd_below : BddBelow S := ⟨0, fun t ht => ht.1.1.le⟩
    have htStar_ge0 : 0 ≤ tStar := le_csInf hSne fun t ht => ht.1.1.le
    have htStar_le1 : tStar ≤ 1 := by
      obtain ⟨t₁, ht₁⟩ := hSne
      exact le_trans (csInf_le hbdd_below ht₁) ht₁.1.2.le
    have hmem_gt : ∀ t ∈ Ioo tStar 1, t ∈ S := by
      intro t ht
      obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbdd_below hSne).mp ht.1
      exact ⟨⟨lt_of_le_of_lt htStar_ge0 ht.1, ht.2⟩,
        integrable_inner_mono ht₁_mem.1.1 ht₁_lt ht.2 ht₁_mem.2⟩
    have hnotmem_lt : ∀ t ∈ Ioo (0 : ℝ) tStar, t ∉ S := by
      intro t ht hmem
      have := csInf_le hbdd_below hmem
      linarith [ht.2]
    have hzero_left : ∀ t ∈ Ioo (0 : ℝ) tStar,
        (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) = 0 := by
      intro t ht
      rw [houter_eq t ⟨ht.1, lt_of_lt_of_le ht.2 htStar_le1⟩]
      have hni : ¬Integrable (inner g w t) volume := fun hi =>
        hnotmem_lt t ht ⟨⟨ht.1, lt_of_lt_of_le ht.2 htStar_le1⟩, hi⟩
      rw [integral_undef hni, mul_zero]
    have hval_right : ∀ t ∈ Ioo tStar 1,
        (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
        ∫ y : ℝ, g y * kernel n w t y := by
      intro t ht
      have hmem := hmem_gt t ht
      rw [houter_eq t hmem.1]
      exact integral_inner_ibp hg hM hmem.1.1 hmem.1.2 hmem.2
    have hrew : ∫ t in (0 : ℝ)..1,
        (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
        ∫ t in Ioo tStar 1, ∫ y : ℝ, g y * kernel n w t y := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      let F : ℝ → ℝ := fun t =>
        ∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)
      have hae_set : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) tStar ∪ Ioo tStar 1 : Set ℝ) := by
        have hsub : Ioo (0 : ℝ) tStar ∪ Ioo tStar 1 ⊆ Ioo (0 : ℝ) 1 :=
          Set.union_subset (Ioo_subset_Ioo_right htStar_le1) (Ioo_subset_Ioo_left htStar_ge0)
        have hdiff : Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) tStar ∪ Ioo tStar 1) ⊆ {tStar} := by
          intro t ht
          simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, not_or] at ht ⊢
          rcases lt_trichotomy t tStar with hlt | rfl | hgt
          · exact absurd ⟨ht.1.1, hlt⟩ ht.2.1
          · rfl
          · exact absurd ⟨hgt, ht.1.2⟩ ht.2.2
        have hnull : volume (Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) tStar ∪ Ioo tStar 1)) = 0 :=
          measure_mono_null hdiff (measure_singleton tStar)
        have hnull2 : volume ((Ioo (0 : ℝ) tStar ∪ Ioo tStar 1) \ Ioo (0 : ℝ) 1) = 0 := by
          refine measure_mono_null (fun t ht => False.elim (ht.2 (hsub ht.1))) measure_empty
        exact (MeasureTheory.ae_eq_set.mpr ⟨hnull, hnull2⟩)
      have hF_right_int : IntegrableOn F (Ioo tStar 1) volume := by
        have hprod := integrable_kernel_prod (w := w) hn htStar_ge0 htStar_le1
        have hgprod : Integrable (fun p : ℝ × ℝ => g p.2 * kernel n w p.1 p.2)
            ((volume.restrict (Ioo tStar 1)).prod volume) := by
          refine (hprod.norm.const_mul M).mono'
            ((hg.continuous.comp continuous_snd).aestronglyMeasurable.mul hprod.1)
            (Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM p.2) (abs_nonneg _)
        have hleft : IntegrableOn (fun t => ∫ y : ℝ, g y * kernel n w t y) (Ioo tStar 1) volume :=
          hgprod.integral_prod_left
        exact hleft.congr_fun (fun t ht => (hval_right t ht).symm) measurableSet_Ioo
      have hF_left_int : IntegrableOn F (Ioo (0 : ℝ) tStar) volume := by
        refine (integrableOn_zero (μ := volume) (s := Ioo (0 : ℝ) tStar)).congr_fun
          (fun t ht => (hzero_left t ht).symm) measurableSet_Ioo
      have hdisj : Disjoint (Ioo (0 : ℝ) tStar) (Ioo tStar 1) :=
        Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
      change ∫ t in Ioo (0 : ℝ) 1, F t = ∫ t in Ioo tStar 1, ∫ y : ℝ, g y * kernel n w t y
      rw [setIntegral_congr_set hae_set,
        setIntegral_union hdisj measurableSet_Ioo hF_left_int hF_right_int]
      have h0 : ∫ t in Ioo (0 : ℝ) tStar, F t = 0 := by
        have hcongr : ∫ t in Ioo (0 : ℝ) tStar, F t = ∫ _t in Ioo (0 : ℝ) tStar, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioo hzero_left
        rw [hcongr]
        simp
      rw [h0, zero_add]
      exact setIntegral_congr_fun measurableSet_Ioo hval_right
    rw [hrew]
    have hprod := integrable_kernel_prod (w := w) hn htStar_ge0 htStar_le1
    have hgprod : Integrable (fun p : ℝ × ℝ => g p.2 * kernel n w p.1 p.2)
        ((volume.restrict (Ioo tStar 1)).prod volume) := by
      refine (hprod.norm.const_mul M).mono'
        ((hg.continuous.comp continuous_snd).aestronglyMeasurable.mul hprod.1)
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM p.2) (abs_nonneg _)
    have hfub : w * ∫ t in Ioo tStar 1, ∫ y : ℝ, g y * kernel n w t y =
        ∫ y : ℝ, g y * K n w tStar y := by
      rw [integral_integral_swap hgprod, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      unfold K
      rw [integral_const_mul, ← mul_assoc, mul_comm w (g y), mul_assoc]
    rw [hfub]
    have hK_int : Integrable (K n w tStar) volume := by
      unfold K
      exact hprod.integral_prod_right.const_mul w
    have hgK_int : Integrable (fun y : ℝ => g y * K n w tStar y) volume := by
      refine (hK_int.norm.const_mul M).mono'
        (hg.continuous.aestronglyMeasurable.mul hK_int.1)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
    calc |∫ y : ℝ, g y * K n w tStar y|
        ≤ ∫ y : ℝ, ‖g y * K n w tStar y‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : ℝ => g y * K n w tStar y)
      _ ≤ ∫ y : ℝ, M * |K n w tStar y| := by
          refine integral_mono hgK_int.norm (hK_int.abs.const_mul M) fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
      _ = M * ∫ y : ℝ, |K n w tStar y| := integral_const_mul M _
      _ ≤ M * (8 * Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left (integral_abs_K_le hn hw htStar_ge0 htStar_le1) hM0
      _ = 8 * Real.sqrt Real.pi * M := by ring
  · have hzero : ∫ t in (0 : ℝ)..1,
        (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Ioo (0 : ℝ) 1,
          (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
          ∫ _t in Ioo (0 : ℝ) 1, (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [houter_eq t ht]
        have hni : ¬Integrable (inner g w t) volume := fun hi => hSne ⟨t, ht, hi⟩
        rw [integral_undef hni, mul_zero]
      rw [hcongr]
      simp
    rw [hzero, mul_zero, abs_zero]
    positivity

end Mo146805Proof

theorem OMA.solution : type_of% @OMA.S_mo_146805.main := by
  intro g hg M hM n hn w
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM 0)
  rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
  · let gNeg : ℝ → ℝ := fun y => g (-y)
    have hgNeg : Differentiable ℝ gNeg := hg.comp differentiable_neg
    have hMNeg : ∀ y, |gNeg y| ≤ M := fun y => hM (-y)
    have hderiv_neg : ∀ y : ℝ, deriv gNeg y = -deriv g (-y) := by
      intro y
      have h1 : HasDerivAt gNeg (deriv g (-y) * (-1)) y :=
        (hg (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
      simpa using h1.deriv
    have heq_inner : ∀ t : ℝ,
        (∫ x : ℝ, t ^ n * deriv gNeg (t * (-w) + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
        -(∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) := by
      intro t
      rw [← integral_neg]
      have hch := integral_neg_eq_self (fun x : ℝ =>
        -(t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2))) volume
      rw [← hch]
      congr 1; ext x
      rw [hderiv_neg]
      have harg : -(t * (-w) + x * Real.sqrt (1 - t ^ 2)) = t * w + -x * Real.sqrt (1 - t ^ 2) := by ring
      rw [harg, neg_sq]
      ring
    have hres := Mo146805Proof.main_pos hgNeg hMNeg hn (neg_pos.mpr hw_neg)
    have heq_outer : (-w) * ∫ t in (0 : ℝ)..1,
        (∫ x : ℝ, t ^ n * deriv gNeg (t * (-w) + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) =
        w * ∫ t in (0 : ℝ)..1,
        (∫ x : ℝ, t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)) := by
      simp_rw [heq_inner]
      rw [intervalIntegral.integral_neg]
      ring
    rwa [heq_outer] at hres
  · simp only [zero_mul, abs_zero]
    positivity
  · exact Mo146805Proof.main_pos hg hM hn hw_pos

