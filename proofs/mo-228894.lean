import OMAStatements.S_mo_228894

namespace OMA.S_mo_228894

noncomputable def chart (t x : ℝ) : ℝ :=
  1 + if t = 1 then x else Real.arsinh ((t - 1) * x) / (t - 1)

noncomputable def inverseChart (t z : ℝ) : ℝ :=
  if t = 1 then z - 1 else Real.sinh ((t - 1) * (z - 1)) / (t - 1)

private theorem chart_dslope_analytic {f : ℝ → ℝ} (hf : ∀ z, AnalyticAt ℝ f z)
    (z : ℝ) : AnalyticAt ℝ (dslope f 0) z := by
  by_cases hz : z = 0
  · subst z
    obtain ⟨p, hp⟩ := hf 0
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hslope : AnalyticAt ℝ (slope f 0) z := by
      rw [show slope f 0 = (fun x : ℝ => (f x - f 0) / x) by
        funext x
        simp only [slope_def_field, sub_zero]]
      exact ((hf z).sub analyticAt_const).div analyticAt_id hz
    exact hslope.congr (dslope_eventuallyEq_slope_of_ne f hz).symm

private theorem chart_dslope_expand {f : ℝ → ℝ} (h0 : f 0 = 0)
    (h1 : deriv f 0 = 1) (u x : ℝ) :
    (if u = 0 then x else f (u * x) / u) = x * dslope f 0 (u * x) := by
  by_cases hu : u = 0
  · simp [hu, h1]
  · rw [if_neg hu, div_eq_iff hu]
    have h := sub_smul_dslope f 0 (u * x)
    simp only [sub_zero, h0, smul_eq_mul] at h
    calc
      f (u * x) = u * x * dslope f 0 (u * x) := h.symm
      _ = x * dslope f 0 (u * x) * u := by ring

theorem chart_analytic (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => chart q.1 q.2) p := by
  have hderiv : deriv Real.arsinh 0 = 1 := by
    simpa using (Real.hasDerivAt_arsinh 0).deriv
  have h : (fun q : ℝ × ℝ => chart q.1 q.2) =
      (fun q : ℝ × ℝ => 1 + q.2 * dslope Real.arsinh 0 ((q.1 - 1) * q.2)) := by
    funext q
    exact congrArg (1 + ·) (by
      simpa only [sub_eq_zero] using chart_dslope_expand Real.arsinh_zero hderiv (q.1 - 1) q.2)
  rw [h]
  have ht : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1 - 1) p :=
    analyticAt_fst.sub analyticAt_const
  have hx : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2) p := analyticAt_snd
  have hf := chart_dslope_analytic (fun _ => Real.analyticAt_arsinh) ((p.1 - 1) * p.2)
  exact analyticAt_const.add (hx.mul (hf.comp (f := fun q : ℝ × ℝ => (q.1 - 1) * q.2) (ht.mul hx)))

theorem inverse_analytic (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => inverseChart q.1 q.2) p := by
  have hderiv : deriv Real.sinh 0 = 1 := by simp [Real.deriv_sinh]
  have h : (fun q : ℝ × ℝ => inverseChart q.1 q.2) =
      (fun q : ℝ × ℝ => (q.2 - 1) * dslope Real.sinh 0 ((q.1 - 1) * (q.2 - 1))) := by
    funext q
    simpa only [inverseChart, sub_eq_zero] using
      chart_dslope_expand Real.sinh_zero hderiv (q.1 - 1) (q.2 - 1)
  rw [h]
  have ht : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1 - 1) p :=
    analyticAt_fst.sub analyticAt_const
  have hx : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2 - 1) p :=
    analyticAt_snd.sub analyticAt_const
  have hf := chart_dslope_analytic (fun _ => Real.analyticAt_sinh) ((p.1 - 1) * (p.2 - 1))
  exact hx.mul (hf.comp (f := fun q : ℝ × ℝ => (q.1 - 1) * (q.2 - 1)) (ht.mul hx))

theorem inverse_chart (t x : ℝ) : inverseChart t (chart t x) = x := by
  by_cases ht : t = 1
  · simp [chart, inverseChart, ht]
  · have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    simp only [chart, inverseChart, if_neg ht, add_sub_cancel_left,
      mul_div_cancel₀ _ hn, Real.sinh_arsinh, mul_div_cancel_left₀ _ hn]

theorem chart_inverse (t z : ℝ) : chart t (inverseChart t z) = z := by
  by_cases ht : t = 1
  · simp [chart, inverseChart, ht]
  · have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    simp only [chart, inverseChart, if_neg ht, mul_div_cancel₀ _ hn, Real.arsinh_sinh,
      mul_div_cancel_left₀ _ hn]
    ring

open MeasureTheory ProbabilityTheory Set

theorem normal_symm : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
  simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))

theorem normal_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  exact integrable_pow_of_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 1) (by simp) n

theorem normal_integrable_id : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := by
  change Integrable (fun x : ℝ => x) (gaussianReal 0 1)
  simpa only [pow_one] using normal_integrable_pow 1

theorem normal_Ioo_pos {a b : ℝ} (hab : a < b) : 0 < gaussianReal 0 1 (Ioo a b) := by
  apply pos_iff_ne_zero.2
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  rw [Real.volume_Ioo] at hv
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' hv

theorem normal_Ioi_pos (R : ℝ) : 0 < gaussianReal 0 1 (Ioi R) := by
  exact (normal_Ioo_pos (show R < R + 1 by linarith)).trans_le
    (measure_mono (fun _ hx => hx.1))

theorem normal_integral_odd (f : ℝ → ℝ) (hf : Measurable f) (hodd : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂gaussianReal 0 1) = 0 := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (Neg.neg : ℝ → ℝ)) (f := f)
    continuous_neg.measurable.aemeasurable hf.aestronglyMeasurable
  rw [normal_symm] at h
  simp_rw [hodd, integral_neg] at h
  linarith

noncomputable def observable (t x : ℝ) : ℝ :=
  chart t (Real.sqrt t * x) * (1 + (t - 1)^2 * (Real.sqrt t * x)^2)⁻¹

private theorem normal_abs_arsinh_le (x : ℝ) : |Real.arsinh x| ≤ |x| := by
  have h (y : ℝ) (hy : 0 ≤ y) : |Real.arsinh y| ≤ |y| := by
    have hy' := Real.arsinh_nonneg_iff.2 hy
    rw [abs_of_nonneg hy', abs_of_nonneg hy]
    exact (Real.self_le_sinh_iff.2 hy').trans_eq (Real.sinh_arsinh y)
  by_cases hx : 0 ≤ x
  · exact h x hx
  · simpa only [Real.arsinh_neg, abs_neg] using h (-x) (neg_nonneg.2 (le_of_not_ge hx))

private theorem normal_center_bound (t x : ℝ) : |chart t x - 1| ≤ |x| := by
  by_cases ht : t = 1
  · simp [chart, ht]
  · simp only [chart, if_neg ht, add_sub_cancel_left, abs_div]
    rw [div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 ht)), mul_comm, ← abs_mul]
    exact normal_abs_arsinh_le _

private theorem normal_weight_le_one (t x : ℝ) :
    (1 + (t - 1)^2 * (Real.sqrt t * x)^2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

theorem observable_bound (t x : ℝ) : |observable t x| ≤ 1 + Real.sqrt t * |x| := by
  let z := Real.sqrt t * x
  have hc : |chart t z| ≤ 1 + |z| := by
    calc
      |chart t z| = |1 + (chart t z - 1)| := by congr 1; ring
      _ ≤ |(1 : ℝ)| + |chart t z - 1| := abs_add_le _ _
      _ ≤ 1 + |z| := by simpa only [abs_one] using add_le_add_right (normal_center_bound t z) 1
  rw [observable, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (1 + (t - 1)^2 * (Real.sqrt t * x)^2)⁻¹)]
  calc
    _ ≤ |chart t z| * 1 := mul_le_mul_of_nonneg_left (normal_weight_le_one t x) (abs_nonneg _)
    _ ≤ 1 + Real.sqrt t * |x| := by
      simpa only [mul_one, z, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)] using hc

private theorem normal_continuous_chart (t : ℝ) : Continuous (chart t) := by
  rcases eq_or_ne t 1 with ht | ht
  · have he : chart t = (fun x => 1 + x) := by
      funext x
      simp only [chart, if_pos ht]
    exact he.symm ▸ (continuous_const.add continuous_id)
  · have he : chart t = (fun x => 1 + Real.arsinh ((t - 1) * x) * (t - 1)⁻¹) := by
      funext x
      simp only [chart, if_neg ht, div_eq_mul_inv]
    have hlin : Continuous (fun x : ℝ => (t - 1) * x) := continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ => 1 + Real.arsinh ((t - 1) * x) * (t - 1)⁻¹) :=
      continuous_const.add (hlin.arsinh.mul continuous_const)
    exact he.symm ▸ hcont

private theorem normal_continuous_weight (t : ℝ) :
    Continuous (fun x : ℝ => (1 + (t - 1)^2 * (Real.sqrt t * x)^2)⁻¹) :=
  Continuous.inv₀ (by fun_prop) (fun _ => by positivity)

private theorem normal_continuous_observable (t : ℝ) : Continuous (observable t) := by
  exact ((normal_continuous_chart t).comp (by fun_prop)).mul (normal_continuous_weight t)

theorem observable_integrable (t : ℝ) : Integrable (observable t) (gaussianReal 0 1) := by
  have h : Integrable (fun x : ℝ => 1 + Real.sqrt t * |x|) (gaussianReal 0 1) := by
    exact (integrable_const _).add (normal_integrable_id.abs.const_mul (Real.sqrt t))
  exact h.mono' (normal_continuous_observable t).aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using observable_bound t x))

theorem normal_reduce {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, observable t x ∂gaussianReal 0 1) =
      ∫ x : ℝ, (1 + t * (t - 1)^2 * x^2)⁻¹ ∂gaussianReal 0 1 := by
  let w (x : ℝ) := (1 + (t - 1)^2 * (Real.sqrt t * x)^2)⁻¹
  have hw : Integrable w (gaussianReal 0 1) := by
    exact (integrable_const (1 : ℝ)).mono' (normal_continuous_weight t).aestronglyMeasurable
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w x by dsimp [w]; positivity)]
        exact normal_weight_le_one t x))
  have hodd (x : ℝ) :
      observable t (-x) - w (-x) = -(observable t x - w x) := by
    by_cases h : t = 1
    · simp only [observable, chart, w, if_pos h, mul_neg, neg_sq]
      ring
    · simp only [observable, chart, w, if_neg h, mul_neg, neg_sq, Real.arsinh_neg, neg_div]
      ring
  have hint := normal_integral_odd (fun x => observable t x - w x)
    ((normal_continuous_observable t).measurable.sub (normal_continuous_weight t).measurable) hodd
  rw [integral_sub (observable_integrable t) hw] at hint
  have heq : ∀ x : ℝ, w x = (1 + t * (t - 1)^2 * x^2)⁻¹ := by
    intro x
    dsimp [w]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht]
    ring
  simpa only [heq] using (sub_eq_zero.mp hint)

section
open MeasureTheory Set Filter Asymptotics
open scoped Topology NNReal ENNReal

private noncomputable def stieltjes (ρ : Measure ℝ) (v : ℝ) : ℝ :=
  ∫ x, (1 + v^2 * x^2)⁻¹ ∂ρ

private noncomputable def evenMoment (ρ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ (2*n) ∂ρ

private theorem evenMoment_nonneg (ρ : Measure ℝ) (n : ℕ) : 0 ≤ evenMoment ρ n := by
  apply integral_nonneg
  intro x
  change 0 ≤ x^(2*n)
  rw [pow_mul]
  positivity

private noncomputable def stieltjesCoeff (ρ : Measure ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (-1 : ℝ) ^ (n/2) * evenMoment ρ (n/2) else 0

private theorem stieltjesCoeff_even (ρ : Measure ℝ) (n : ℕ) :
    stieltjesCoeff ρ (2*n) = (-1 : ℝ)^n * evenMoment ρ n := by
  have h₁ : (2*n)%2 = 0 := by omega
  have h₂ : (2*n)/2 = n := by omega
  simp [stieltjesCoeff, h₁, h₂]

private theorem stieltjesCoeff_odd (ρ : Measure ℝ) (n : ℕ) :
    stieltjesCoeff ρ (2*n+1) = 0 := by
  rw [stieltjesCoeff, if_neg (by omega)]

private noncomputable def stieltjesSeries (ρ : Measure ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (stieltjesCoeff ρ)

private theorem stieltjesSeries_apply (ρ : Measure ℝ) (n : ℕ) (v : ℝ) :
    (stieltjesSeries ρ n fun _ => v) = stieltjesCoeff ρ n * v^n := by
  rw [stieltjesSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private theorem stieltjes_partial_even (ρ : Measure ℝ) (n : ℕ) (v : ℝ) :
    (stieltjesSeries ρ).partialSum (2*n) v =
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * evenMoment ρ i * v^(2*i) := by
  induction n with
  | zero => simp [FormalMultilinearSeries.partialSum]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, FormalMultilinearSeries.partialSum,
      Finset.sum_range_succ, Finset.sum_range_succ]
    change (stieltjesSeries ρ).partialSum (2*n) v +
      (stieltjesSeries ρ (2*n) fun _ => v) + (stieltjesSeries ρ (2*n+1) fun _ => v) = _
    rw [ih, Finset.sum_range_succ]
    simp only [stieltjesSeries_apply, stieltjesCoeff_even, stieltjesCoeff_odd, zero_mul, add_zero]

private theorem stieltjes_partial_odd (ρ : Measure ℝ) (n : ℕ) (v : ℝ) :
    (stieltjesSeries ρ).partialSum (2*n+1) v =
      (stieltjesSeries ρ).partialSum (2*(n+1)) v := by
  rw [show 2*(n+1)=2*n+1+1 by omega]
  conv_rhs => rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
  change _ = (stieltjesSeries ρ).partialSum (2*n+1) v + (stieltjesSeries ρ (2*n+1) fun _ => v)
  rw [stieltjesSeries_apply, stieltjesCoeff_odd, zero_mul, add_zero]

private theorem geometric_stieltjes {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (1+u)⁻¹ - (∑ i ∈ Finset.range n, (-u)^i) = (-u)^n / (1+u) := by
  have hpos : 0 < 1+u := by linarith
  have hsum := geom_sum_mul_of_le_one (show -u ≤ 1 by linarith) n
  rw [show 1 - -u = 1+u by ring] at hsum
  rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne', hsum]
  ring

private theorem stieltjes_remainder (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ (2*n)) ρ) (n : ℕ) (v : ℝ) :
    ‖stieltjes ρ v - (stieltjesSeries ρ).partialSum (2*n) v‖ ≤
      evenMoment ρ n * ‖v‖^(2*n) := by
  let a (x : ℝ) := (1+v^2*x^2)⁻¹
  let b (i : ℕ) (x : ℝ) := (-1 : ℝ)^i * v^(2*i) * x^(2*i)
  have hpos (x : ℝ) : 0 < 1+v^2*x^2 := by positivity
  have hle (x : ℝ) : 0 ≤ a x ∧ a x ≤ 1 := by
    exact ⟨inv_nonneg.mpr (hpos x).le, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
  have ha : Integrable a ρ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold a; fun_prop)
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hle x).1] using (hle x).2
  have hb (i : ℕ) : Integrable (b i) ρ := (hmom i).const_mul _
  have hb_sum : Integrable (fun x => ∑ i ∈ Finset.range n, b i x) ρ :=
    integrable_finsetSum _ (fun i _ => hb i)
  have hpoint (x : ℝ) :
      a x - (∑ i ∈ Finset.range n, b i x) = (-(v^2*x^2))^n / (1+v^2*x^2) := by
    have heq (i : ℕ) : b i x = (-(v^2*x^2))^i := by
      unfold b
      rw [show -(v^2*x^2) = (-1)*(v^2*x^2) by ring, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    simp only [heq, a]
    exact geometric_stieltjes (by positivity) n
  have hrewrite : stieltjes ρ v - (stieltjesSeries ρ).partialSum (2*n) v =
      ∫ x, (a x - ∑ i ∈ Finset.range n, b i x) ∂ρ := by
    rw [integral_sub ha hb_sum, integral_finsetSum _ (fun i _ => hb i), stieltjes_partial_even]
    unfold stieltjes
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold b evenMoment
    rw [integral_const_mul]
    ring
  have hbound (x : ℝ) : ‖a x - ∑ i ∈ Finset.range n, b i x‖ ≤ ‖v‖^(2*n) * x^(2*n) := by
    rw [hpoint, norm_div, norm_pow, norm_neg, norm_mul, norm_pow, norm_pow,
      mul_pow, ← pow_mul, ← pow_mul, Real.norm_of_nonneg (hpos x).le]
    rw [show ‖x‖^(2*n) = x^(2*n) by simp [pow_mul, Real.norm_eq_abs, sq_abs]]
    apply div_le_self (by rw [pow_mul x]; positivity)
    exact le_add_of_nonneg_right (by positivity)
  rw [hrewrite]
  calc
    _ ≤ ∫ x, ‖a x - ∑ i ∈ Finset.range n, b i x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖v‖^(2*n) * x^(2*n) ∂ρ :=
      integral_mono (ha.sub hb_sum).norm ((hmom n).const_mul _) hbound
    _ = _ := by rw [integral_const_mul, evenMoment]; ring

private theorem stieltjes_asymptotic (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ (2*n)) ρ) (k : ℕ) :
    (fun v => stieltjes ρ v - (stieltjesSeries ρ).partialSum k v)
      =O[𝓝 (0:ℝ)] fun v => ‖v‖^k := by
  have heven (n : ℕ) :
      (fun v => stieltjes ρ v - (stieltjesSeries ρ).partialSum (2*n) v)
        =O[𝓝 (0:ℝ)] fun v => ‖v‖^(2*n) := by
    refine IsBigO.of_bound (evenMoment ρ n) (Eventually.of_forall fun v => ?_)
    rw [norm_pow, norm_norm]
    exact stieltjes_remainder ρ hmom n v
  have ha : ∃ n : ℕ, k = 2*n ∨ k = 2*n+1 := ⟨k/2, by omega⟩
  rcases ha with ⟨n, rfl | rfl⟩
  · exact heven n
  · have hb := (heven (n+1)).trans (isLittleO_norm_pow_norm_pow (by omega : 2*n+1 < 2*(n+1))).isBigO
    simpa only [← stieltjes_partial_odd ρ] using hb

private theorem series_eq_of_asymptotic {f : ℝ → ℝ} {p q : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt f p 0)
    (hq : ∀ k : ℕ, (fun v => f v - q.partialSum k v) =O[𝓝 (0:ℝ)] fun v => ‖v‖^k) :
    ∀ n : ℕ, p.coeff n = q.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ha : (fun v => f v - p.partialSum (n+1) v) =O[𝓝 (0:ℝ)] fun v => ‖v‖^(n+1) := by
      simpa only [zero_add] using hp.isBigO_sub_partialSum_pow (n+1)
    have hd := (hq (n+1)).sub ha
    have heq (v : ℝ) :
        f v - q.partialSum (n+1) v - (f v - p.partialSum (n+1) v) =
          ((p n - q n) fun _ => v) := by
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        sub_apply]
      have hs : (∑ i ∈ Finset.range n, p i (fun _ => v)) =
          ∑ i ∈ Finset.range n, q i (fun _ => v) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ih i (Finset.mem_range.mp hi),
          ← FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      rw [hs]
      ring
    have hdiff : (fun v => ((p n - q n) fun _ => v))
        =O[𝓝 (0:ℝ)] fun v => ‖v‖^(n+1) :=
      hd.congr' (Eventually.of_forall heq) EventuallyEq.rfl
    have hzero := hdiff.continuousMultilinearMap_apply_eq_zero 1
    apply sub_eq_zero.mp
    simpa only [sub_apply, FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul] using hzero

private theorem tail_moment_lower (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ (2*n)) ρ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ρ.real (Ioi r⁻¹) ≤ evenMoment ρ n * r^(2*n) := by
  have htail :
      ∫ x in Ioi r⁻¹, (1:ℝ) ∂ρ ≤ ∫ x in Ioi r⁻¹, x^(2*n) * r^(2*n) ∂ρ := by
    apply setIntegral_mono_on (integrable_const _).integrableOn ((hmom n).mul_const _).integrableOn measurableSet_Ioi
    intro x hx
    rw [← mul_pow, ← one_pow (2*n)]
    apply pow_le_pow_left₀ (by positivity)
    calc
      1 = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
      _ ≤ x * r := mul_le_mul_of_nonneg_right hx.le hr.le
  have htail' : (∫ x in Ioi r⁻¹, x^(2*n) * r^(2*n) ∂ρ) ≤
      ∫ x, x^(2*n) * r^(2*n) ∂ρ :=
    setIntegral_le_integral ((hmom n).mul_const _) (Eventually.of_forall fun x => by
      change 0 ≤ x^(2*n) * r^(2*n)
      rw [pow_mul x]
      positivity)
  simpa [setIntegral_const, integral_mul_const, evenMoment] using htail.trans htail'

/-- If a probability law has all even moments and an unbounded right tail,
its Stieltjes transform in the squared variable cannot be analytic at zero. -/
theorem stieltjes_not_analytic (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ (2*n)) ρ)
    (hlarge : ∀ R : ℝ, 0 < ρ (Ioi R)) :
    ¬ AnalyticAt ℝ (fun v : ℝ => ∫ x, (1+v^2*x^2)⁻¹ ∂ρ) 0 := by
  rintro ⟨p, hp⟩
  have hcoeff := series_eq_of_asymptotic hp (stieltjes_asymptotic ρ hmom)
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos with ⟨r, hr, hr'⟩
  have hr_pos : 0 < (r:ℝ) := by exact_mod_cast hr
  have hseq : Tendsto (fun n => ‖p (2*n)‖ * (r:ℝ)^(2*n)) atTop (𝓝 0) :=
    (p.summable_norm_mul_pow hr').tendsto_atTop_zero.comp
      (tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id)
  have heven (n : ℕ) : ‖p (2*n)‖ = evenMoment ρ n := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hcoeff, FormalMultilinearSeries.coeff]
    change ‖(stieltjesSeries ρ (2*n) fun _ => (1:ℝ))‖ = _
    rw [stieltjesSeries_apply, stieltjesCoeff_even]
    simp [norm_mul, norm_pow, Real.norm_of_nonneg (evenMoment_nonneg ρ n)]
  simp only [heven] at hseq
  have hnonpos : ρ.real (Ioi ((r:ℝ)⁻¹)) ≤ 0 :=
    ge_of_tendsto hseq (Eventually.of_forall (tail_moment_lower ρ hmom hr_pos))
  exact (not_lt_of_ge hnonpos)
    (ENNReal.toReal_pos (ne_of_gt (hlarge _)) (measure_ne_top _ _))

/-- The time change `v = sqrt(t) * (t-1)` is an analytic local coordinate at 1. -/
theorem time_not_analytic (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hmom : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ (2*n)) ρ)
    (hlarge : ∀ R : ℝ, 0 < ρ (Ioi R)) :
    ¬ AnalyticAt ℝ (fun t : ℝ => ∫ x, (1 + t * (t-1)^2*x^2)⁻¹ ∂ρ) 1 := by
  let u (t : ℝ) := Real.sqrt t * (t-1)
  have hu := show AnalyticAt ℝ u 1 from by
    have hs : AnalyticAt ℝ Real.sqrt 1 := by
      have hlog : AnalyticAt ℝ Real.log 1 := analyticAt_log (by norm_num)
      apply (analyticAt_rexp.comp (analyticAt_const.mul hlog : AnalyticAt ℝ
        (fun t : ℝ => (1/2 : ℝ) * Real.log t) 1)).congr
      filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
      change Real.exp ((1/2:ℝ) * Real.log t) = Real.sqrt t
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
    exact hs.mul (analyticAt_id.sub analyticAt_const)
  have hu' : deriv u 1 ≠ 0 := by
    have H := (Real.hasDerivAt_sqrt (x := 1) one_ne_zero).mul
      ((hasDerivAt_id (1 : ℝ)).sub_const 1)
    have hval : 1 / (2 * Real.sqrt 1) * (id (1:ℝ)-1) + Real.sqrt 1 * 1 = 1 := by norm_num
    rw [hval] at H
    have hderiv : deriv u 1 = 1 := H.deriv
    exact hderiv.trans_ne one_ne_zero
  intro h
  have hcomp : AnalyticAt ℝ (stieltjes ρ ∘ u) 1 := by
    apply h.congr
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht
    change (∫ x, (1 + t * (t-1)^2*x^2)⁻¹ ∂ρ) =
      ∫ x, (1 + (Real.sqrt t * (t-1))^2*x^2)⁻¹ ∂ρ
    simp only [mul_pow, Real.sq_sqrt ht.le]
  have hz : u 1 = 0 := by simp [u]
  exact stieltjes_not_analytic ρ hmom hlarge
    (hz ▸ (analyticAt_comp_iff_of_deriv_ne_zero hu hu').mp hcomp)

end

open Filter
open scoped Topology

private theorem along_joint {F : FieldFn} (h : joint F) (v : ℝ × ℝ) :
    joint (along v F) := by
  intro p
  exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp (h p).fderiv

private theorem subst_joint {F G : FieldFn} (hf : joint F) (hg : joint G) :
    joint (fun t z => F t (G t z)) := by
  intro p
  have hp : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1, G q.1 q.2)) p :=
    analyticAt_fst.prod (hg p)
  exact (hf _).comp hp

private theorem drift_joint {F G : FieldFn} (hf : joint F) (hg : joint G) :
    joint (drift F G) := by
  intro p
  have ht := subst_joint (along_joint hf (1,0)) hg p
  have hxx := subst_joint (along_joint (along_joint hf (0,1)) (0,1)) hg p
  exact ht.add hxx.div_const

private theorem chart_dx (t x : ℝ) :
    along (0,1) chart t x = (Real.sqrt (1 + (t - 1)^2 * x^2))⁻¹ := by
  have hx : HasDerivAt (chart t) (along (0,1) chart t x) x :=
    (chart_analytic (t,x)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  apply hx.unique
  change HasDerivAt (fun y => chart t y) _ x
  by_cases h : t = 1
  · subst t
    simpa [chart] using (hasDerivAt_id x).const_add (1 : ℝ)
  · have hne := sub_ne_zero.mpr h
    have hd := ((((hasDerivAt_id x).const_mul (t - 1)).arsinh).div_const (t - 1)).const_add 1
    simpa [chart, h, smul_eq_mul, mul_pow, mul_div_cancel_right₀ _ hne] using hd

private theorem sigma_range (t z : ℝ) :
    0 < diffusion chart inverseChart t z ∧ diffusion chart inverseChart t z ≤ 1 := by
  rw [diffusion, chart_dx]
  have h : 1 ≤ Real.sqrt (1 + (t - 1)^2 * (inverseChart t z)^2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h⟩

private theorem density_eq : density chart inverseChart = observable := by
  funext t x
  simp only [density, diffusion, inverse_chart, chart_dx, inv_pow, observable]
  rw [Real.sq_sqrt (by positivity)]

private theorem continuous_average : Continuous (meanDensity chart inverseChart) := by
  unfold meanDensity
  simp only [density_eq]
  apply continuous_iff_continuousAt.mpr
  intro s
  have hi : Integrable (fun x : ℝ => 1 + (Real.sqrt s + 1) * |x|) (gaussianReal 0 1) :=
    (integrable_const 1).add (normal_integrable_id.abs.const_mul _)
  refine continuousAt_of_dominated (F := observable)
    (Eventually.of_forall fun t => (observable_integrable t).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [Real.continuous_sqrt.continuousAt.eventually
      (gt_mem_nhds (show Real.sqrt s < Real.sqrt s + 1 from lt_add_one _))] with t ht
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    exact (observable_bound t x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)) _)
  · refine ae_of_all _ fun x => ?_
    have hc : Continuous (fun p : ℝ × ℝ => chart p.1 p.2) :=
      continuous_iff_continuousAt.mpr fun p => (chart_analytic p).continuousAt
    have hf : Continuous (fun t => chart t (Real.sqrt t * x)) :=
      hc.comp (continuous_id.prodMk (Real.continuous_sqrt.mul continuous_const))
    apply Continuous.continuousAt
    exact hf.mul ((continuous_const.add
      (((continuous_id.sub continuous_const).pow 2).mul
        ((Real.continuous_sqrt.mul continuous_const).pow 2))).inv₀ (fun t => by
          dsimp
          positivity))

private theorem integral_obstruction :
    ¬ AnalyticAt ℝ (expectedIntegral chart inverseChart) 1 := by
  intro han
  apply time_not_analytic (gaussianReal 0 1) (fun n => normal_integrable_pow (2*n))
    normal_Ioi_pos
  apply han.deriv.congr
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have hdiff : HasDerivAt (expectedIntegral chart inverseChart)
      (meanDensity chart inverseChart t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_average.intervalIntegrable 0 t)
      (continuous_average.stronglyMeasurableAtFilter _ _) continuous_average.continuousAt
  rw [hdiff.deriv, meanDensity, density_eq]
  exact normal_reduce ht.le

end OMA.S_mo_228894

open OMA.S_mo_228894

theorem OMA.solution : type_of% @OMA.S_mo_228894.main := by
  refine ⟨chart, inverseChart, ?_, chart_analytic, inverse_analytic,
    inverse_chart, chart_inverse, drift_joint chart_analytic inverse_analytic,
    subst_joint (F := along (0,1) chart) (G := inverseChart) (along_joint chart_analytic (0,1)) inverse_analytic, sigma_range,
    ?_, ?_, continuous_average, integral_obstruction⟩
  · norm_num [chart]
  · rw [density_eq]
    exact observable_bound
  · rw [density_eq]
    exact observable_integrable
