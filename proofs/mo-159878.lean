import OMAStatements.S_mo_159878

namespace NeumannHeat

open OMA.S_mo_159878

open Set MeasureTheory MeasureTheory.Measure Filter Real
open scoped Topology Interval

private def q (n : ℕ) : ℝ := 2 ^ n

private noncomputable def decay (n : ℕ) (t : ℝ) : ℝ :=
  exp (-(q n ^ 4) * t)

private noncomputable def Uterm (n : ℕ) (t x : ℝ) : ℝ :=
  (q n ^ 4)⁻¹ * decay n t * cos (q n ^ 2 * x)

private noncomputable def Xterm (n : ℕ) (t x : ℝ) : ℝ :=
  -(q n ^ 2)⁻¹ * decay n t * sin (q n ^ 2 * x)

private noncomputable def Tterm (n : ℕ) (t x : ℝ) : ℝ :=
  -decay n t * cos (q n ^ 2 * x)

private noncomputable def U (t x : ℝ) : ℝ := ∑' n, Uterm n t x
private noncomputable def X (t x : ℝ) : ℝ := ∑' n, Xterm n t x
private noncomputable def W (t x : ℝ) : ℝ := ∑' n, Tterm n t x

private theorem q_pos (n : ℕ) : 0 < q n := by
  unfold q
  positivity

private theorem summable_q (j : ℕ) (hj : j ≠ 0) : Summable (fun n => (q n ^ j)⁻¹) := by
  have h : Summable (fun n : ℕ => ((2 : ℝ) ^ j)⁻¹ ^ n) := by
    apply summable_geometric_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hj)
  convert h using 1
  ext n
  simp_rw [q, ← inv_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem decay_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : decay n t ≤ 1 := by
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht)

private theorem exp_rpow_bound {r : ℝ} (hr : 0 < r) :
    exp (-r) ≤ r ^ (-(1/4) : ℝ) := by
  rw [exp_neg, rpow_neg hr.le]
  apply inv_anti₀ (rpow_pos_of_pos hr _)
  by_cases h : r ≤ 1
  · exact (rpow_le_one hr.le h (by norm_num)).trans (one_le_exp (by linarith))
  · have h' : (1 : ℝ) ≤ r := le_of_not_ge h
    calc
      r ^ (1/4 : ℝ) ≤ r ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h' (by norm_num)
      _ = r := rpow_one _
      _ ≤ exp r := by linarith [add_one_le_exp r]

private theorem decay_rpow_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    decay n t ≤ (q n ^ 1)⁻¹ * t ^ (-(1/4) : ℝ) := by
  unfold decay
  rw [neg_mul]
  refine (exp_rpow_bound (mul_pos (pow_pos (q_pos n) _) ht)).trans_eq ?_
  rw [mul_rpow (pow_nonneg (q_pos n).le _) ht.le, ← rpow_natCast_mul (q_pos n).le,
    show ((4 : ℕ) : ℝ) * (-(1/4) : ℝ) = -1 by norm_num, Real.rpow_neg_one, pow_one]

private theorem decay_pos (n : ℕ) (t : ℝ) : 0 < decay n t := exp_pos _

private theorem Ubound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖Uterm n t x‖ ≤ (q n ^ 4)⁻¹ := by
  simp only [Real.norm_eq_abs, Uterm, abs_mul, abs_inv, abs_pow, abs_of_pos (q_pos n),
    abs_of_pos (decay_pos n t), mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (decay_bound n ht) (abs_nonneg _) (abs_cos_le_one _))

private theorem Xbound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖Xterm n t x‖ ≤ (q n ^ 2)⁻¹ := by
  simp only [Real.norm_eq_abs, Xterm, abs_mul, abs_neg, abs_inv, abs_pow, abs_of_pos (q_pos n),
    abs_of_pos (decay_pos n t), mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (decay_bound n ht) (abs_nonneg _) (abs_sin_le_one _))

private theorem Wbound (n : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (x : ℝ) :
    ‖Tterm n t x‖ ≤ (q n ^ 1)⁻¹ * a ^ (-(1/4) : ℝ) := by
  simp only [Real.norm_eq_abs, Tterm, abs_mul, abs_neg, abs_of_pos (decay_pos n t)]
  refine (mul_le_of_le_one_right (decay_pos n t).le (abs_cos_le_one _)).trans ?_
  apply le_trans _ (decay_rpow_bound n ha)
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr (by positivity))

private theorem Usum {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : Summable (fun n => Uterm n t x) :=
  .of_norm_bounded (summable_q 4 (by decide)) (fun n => Ubound n ht x)

private theorem Xsum {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : Summable (fun n => Xterm n t x) :=
  .of_norm_bounded (summable_q 2 (by decide)) (fun n => Xbound n ht x)

private theorem Wsum {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (fun n => Tterm n t x) :=
  .of_norm_bounded ((summable_q 1 (by decide)).mul_right _) (fun n => Wbound n ht le_rfl x)

private theorem contU :
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2) (Ici 0 ×ˢ univ) := by
  apply continuousOn_tsum (u := fun n => (q n ^ 4)⁻¹)
  · intro n
    unfold Uterm decay
    fun_prop
  · exact summable_q 4 (by decide)
  · intro n p hp
    exact Ubound n hp.1 p.2

private theorem contX :
    ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) (Ici 0 ×ˢ univ) := by
  apply continuousOn_tsum (u := fun n => (q n ^ 2)⁻¹)
  · intro n
    unfold Xterm decay
    fun_prop
  · exact summable_q 2 (by decide)
  · intro n p hp
    exact Xbound n hp.1 p.2

private theorem contWAt (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ => W z.1 z.2) p := by
  let a := p.1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) (Ioi a ×ˢ univ) := by
    apply continuousOn_tsum (u := fun n => (q n ^ 1)⁻¹ * a ^ (-(1/4) : ℝ))
    · intro n
      unfold Tterm decay
      fun_prop
    · exact (summable_q 1 (by decide)).mul_right _
    · intro n z hz
      exact Wbound n ha (le_of_lt hz.1) z.2
  apply hc.continuousAt
  apply (isOpen_Ioi.prod isOpen_univ).mem_nhds
  refine ⟨?_, mem_univ _⟩
  change p.1 / 2 < p.1
  linarith

private theorem contW {t : ℝ} (ht : 0 < t) : Continuous (W t) :=
  continuous_iff_continuousAt.2 (fun x => (contWAt (t, x) ht).comp (by fun_prop))

private theorem deriv_Uterm_x (n : ℕ) (t x : ℝ) :
    HasDerivAt (Uterm n t) (Xterm n t x) x := by
  have h := ((hasDerivAt_id x).const_mul (q n ^ 2)).cos.const_mul ((q n ^ 4)⁻¹ * decay n t)
  unfold Uterm Xterm
  have hn := (q_pos n).ne'
  convert h using 1 <;> try rfl
  simp only [id_eq, mul_one]
  field_simp [hn]

private theorem deriv_Xterm_x (n : ℕ) (t x : ℝ) :
    HasDerivAt (Xterm n t) (Tterm n t x) x := by
  have h := ((hasDerivAt_id x).const_mul (q n ^ 2)).sin.const_mul (-(q n ^ 2)⁻¹ * decay n t)
  unfold Xterm Tterm
  have hn := (q_pos n).ne'
  convert h using 1 <;> try rfl
  simp only [id_eq, mul_one]
  field_simp [hn]

private theorem deriv_Uterm_t (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => Uterm n s x) (Tterm n t x) t := by
  have h := (((hasDerivAt_id t).const_mul (-(q n ^ 4))).exp.const_mul
    (q n ^ 4)⁻¹).mul_const (cos (q n ^ 2 * x))
  unfold Uterm Tterm decay
  have hn := (q_pos n).ne'
  convert h using 1 <;> try rfl
  simp only [id_eq, mul_one]
  field_simp [hn]

private theorem deriv_U_x {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : HasDerivAt (U t) (X t x) x :=
  hasDerivAt_tsum (summable_q 2 (by decide)) (deriv_Uterm_x · t)
    (fun n => Xbound n ht) (Usum ht (0 : ℝ)) x

private theorem deriv_X_x {t : ℝ} (ht : 0 < t) (x : ℝ) : HasDerivAt (X t) (W t x) x :=
  hasDerivAt_tsum ((summable_q 1 (by decide)).mul_right (t ^ (-(1/4) : ℝ)))
    (deriv_Xterm_x · t) (fun n => Wbound n ht le_rfl) (Xsum ht.le (0 : ℝ)) x

private theorem deriv_U_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => U s x) (W t x) t := by
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ht' : t ∈ Ioi a := by change t / 2 < t; linarith
  exact hasDerivAt_tsum_of_isPreconnected ((summable_q 1 (by decide)).mul_right (a ^ (-(1/4) : ℝ)))
    isOpen_Ioi (convex_Ioi a).isPreconnected (fun n s _ => deriv_Uterm_t n s x)
    (fun n s hs => Wbound n ha (le_of_lt hs) x) ht' (Usum ht.le x) ht'

private theorem flux_zero (t : ℝ) : X t 0 = 0 ∧ X t π = 0 := by
  constructor
  · simp [X, Xterm]
  · have hsin (n : ℕ) : sin (q n ^ 2 * π) = 0 := by
      have hn : ((((2 : ℕ) ^ n) ^ 2 : ℕ) : ℝ) = q n ^ 2 := by
        simp only [q, Nat.cast_pow, Nat.cast_ofNat]
      rw [← hn]
      exact Real.sin_nat_mul_pi (((2 : ℕ) ^ n) ^ 2)
    simp [X, Xterm, hsin]

private theorem measU : Measurable (fun p : ℝ × ℝ => U p.1 p.2) := by
  apply Measurable.tsum
  intro n
  unfold Uterm decay
  fun_prop

private theorem measX : Measurable (fun p : ℝ × ℝ => X p.1 p.2) := by
  apply Measurable.tsum
  intro n
  unfold Xterm decay
  fun_prop

private theorem measW : Measurable (fun p : ℝ × ℝ => W p.1 p.2) := by
  apply Measurable.tsum
  intro n
  unfold Tterm decay
  fun_prop

private theorem ae_time_pos : ∀ᵐ p : ℝ × ℝ ∂cylinderMeasure, 0 < p.1 := by
  unfold cylinderMeasure timeMeasure spaceMeasure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact hp.1.1

private theorem norm_tsum_bounded {f g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ n, ‖f n‖ ≤ g n) : ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum h hs hg)

private theorem U_bdd {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖U t x‖ ≤ ∑' n, (q n ^ 4)⁻¹ :=
  norm_tsum_bounded (summable_q 4 (by decide)) (fun n => Ubound n ht x)

private theorem X_bdd {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖X t x‖ ≤ ∑' n, (q n ^ 2)⁻¹ :=
  norm_tsum_bounded (summable_q 2 (by decide)) (fun n => Xbound n ht x)

private noncomputable def C : ℝ := ∑' n, (q n ^ 1)⁻¹

private theorem W_bdd {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖W t x‖ ≤ C * t ^ (-(1/4) : ℝ) := by
  have h := (summable_q 1 (by decide)).mul_right (t ^ (-(1/4) : ℝ))
  exact (norm_tsum_bounded h (fun n => Wbound n ht le_rfl x)).trans_eq tsum_mul_right

private theorem energy_U : SquareIntegrable U :=
  MemLp.of_bound measU.aestronglyMeasurable _
    (ae_time_pos.mono fun p hp => U_bdd hp.le p.2)

private theorem energy_X : SquareIntegrable X :=
  MemLp.of_bound measX.aestronglyMeasurable _
    (ae_time_pos.mono fun p hp => X_bdd hp.le p.2)

private theorem rpow_int {r : ℝ} (hr : -1 < r) :
    Integrable (fun t : ℝ => t ^ r) timeMeasure :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hr

private theorem energy_W : SquareIntegrable W := by
  refine (memLp_two_iff_integrable_sq measW.aestronglyMeasurable).2 ?_
  apply (((rpow_int (show -1 < (-1/2 : ℝ) by norm_num)).const_mul (C ^ 2)).comp_fst
    spaceMeasure).mono'
  · exact (measW.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_time_pos] with p hp
    have h := pow_le_pow_left₀ (norm_nonneg _) (W_bdd hp p.2) 2
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le, show (-(1/4) : ℝ) * ((2 : ℕ) : ℝ) = -1/2 by norm_num] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (W p.1 p.2))]
    simpa only [Real.norm_eq_abs, sq_abs] using h

private theorem interval_W (x : ℝ) : IntervalIntegrable (fun t => W t x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine ((rpow_int (show -1 < (-(1/4) : ℝ) by norm_num)).const_mul C).mono' ?_ ?_
  · exact (measW.comp (by fun_prop : Measurable (fun t : ℝ => (t, x)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with t ht
    exact W_bdd ht.1 x

private theorem weak_U_x {t : ℝ} (ht : 0 ≤ t) : WeakDeriv 0 π (U t) (X t) := by
  intro test test' hd hc h0 hπ
  have hx : Continuous (X t) := contX.comp_continuous
    (f := fun x : ℝ => (t, x)) (by fun_prop) (fun x => ⟨ht, mem_univ x⟩)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => deriv_U_x ht x) (fun x _ => hd x)
    (hx.intervalIntegrable 0 π) (hc.intervalIntegrable 0 π)
  rw [h0, hπ, mul_zero, mul_zero, sub_self, zero_sub] at h
  linarith

private theorem weak_U_t (x : ℝ) : WeakDeriv 0 1 (fun t => U t x) (fun t => W t x) := by
  intro test test' hd hc h0 h1
  have hu : ContinuousOn (fun t => U t x) [[(0 : ℝ), 1]] :=
    contU.comp (f := fun t : ℝ => (t, x)) (by fun_prop)
      (fun t ht => ⟨(show t ∈ Icc (0 : ℝ) 1 by simpa only [uIcc_of_le zero_le_one] using ht).1,
        mem_univ x⟩)
  have htest : Continuous test := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu htest.continuousOn
    (fun t ht => deriv_U_t (by simpa only [min_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using ht.1) x) (fun t _ => hd t)
    (interval_W x) (hc.intervalIntegrable 0 1)
  rw [h0, h1, mul_zero, mul_zero, sub_self, zero_sub] at h
  linarith

private theorem weak_heat (φ φx : ℝ → ℝ → ℝ) (hφ : EnergyTest φ φx) :
    (∫ t, (∫ x, (W t x * φ t x + X t x * φx t x) ∂spaceMeasure) ∂timeMeasure) = 0 := by
  have hWφ : Integrable (fun p : ℝ × ℝ => W p.1 p.2 * φ p.1 p.2) cylinderMeasure :=
    energy_W.integrable_mul hφ.1
  have hXφx : Integrable (fun p : ℝ × ℝ => X p.1 p.2 * φx p.1 p.2) cylinderMeasure :=
    energy_X.integrable_mul hφ.2.1
  apply integral_eq_zero_of_ae
  filter_upwards [hφ.2.2, hWφ.prod_right_ae, hXφx.prod_right_ae,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with t hd hW hX ht
  have hc := contW ht.1
  have h := hd (X t) (W t) (deriv_X_x ht.1) hc (flux_zero t).1 (flux_zero t).2
  simp only [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo] at h
  rw [integral_add hW hX]
  simp_rw [mul_comm (W t _), mul_comm (X t _)]
  change (∫ x in Ioo 0 π, φ t x * W t x) + (∫ x in Ioo 0 π, φx t x * X t x) = 0
  linarith

private theorem grows (N : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ (q N ^ 4)⁻¹) :
    N * exp (-1) ≤ ‖W t 0‖ := by
  have hsum : Summable (fun n => decay n t) := by
    simpa [Tterm] using (Wsum ht (0 : ℝ)).neg
  have hW : W t 0 = -(∑' n, decay n t) := by simp [W, Tterm, tsum_neg]
  rw [hW, norm_neg, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => (decay_pos n t).le))]
  have hpow (n : ℕ) (hn : n ∈ Finset.range N) : q n ^ 4 ≤ q N ^ 4 :=
    pow_le_pow_left₀ (q_pos n).le (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hn).le) 4
  calc
    (N : ℝ) * exp (-1) = ∑ _n ∈ Finset.range N, exp (-1) := by simp
    _ ≤ ∑ n ∈ Finset.range N, decay n t := by
      apply Finset.sum_le_sum
      intro n hn
      apply exp_le_exp.mpr
      rw [neg_mul, neg_le_neg_iff]
      calc
        q n ^ 4 * t ≤ q N ^ 4 * t := mul_le_mul_of_nonneg_right (hpow n hn) ht.le
        _ ≤ q N ^ 4 * (q N ^ 4)⁻¹ := mul_le_mul_of_nonneg_left ht' (by positivity)
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (q_pos N).ne')
    _ ≤ ∑' n, decay n t := hsum.sum_le_tsum _ (fun n _ => (decay_pos n t).le)

private theorem unbounded_W : ¬ MemLp (fun p : ℝ × ℝ => W p.1 p.2) ⊤ cylinderMeasure := by
  intro hm
  have hsmall := hm.eLpNorm_lt_top
  rw [eLpNorm_exponent_top, eLpNormEssSup_lt_top_iff_isBoundedUnder] at hsmall
  obtain ⟨B, hB⟩ := hsmall
  change ∀ᵐ p : ℝ × ℝ ∂cylinderMeasure, ‖W p.1 p.2‖₊ ≤ B at hB
  have hb : ∀ᵐ t ∂timeMeasure, ∀ᵐ x ∂spaceMeasure, ‖W t x‖ ≤ (B : ℝ) :=
    ae_ae_of_ae_prod (show ∀ᵐ p : ℝ × ℝ ∂cylinderMeasure, ‖W p.1 p.2‖ ≤ (B : ℝ) from
      hB.mono fun p hp => by exact_mod_cast hp)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / exp (-1))
  let a := min 1 (q N ^ 4)⁻¹
  have ha : 0 < a := lt_min zero_lt_one (inv_pos.mpr (pow_pos (q_pos N) _))
  have hs : Ioo 0 a ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (min_le_left _ _)
  have ht := ae_restrict_of_ae_restrict_of_subset hs hb
  obtain ⟨t, hta, hbt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((measure_Ioo_pos (volume : Measure ℝ)).2 ha).ne' ht
  have hbc : (fun x => max (‖W t x‖ - (B : ℝ)) 0) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 π)] 0 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hbt.mono fun x hx => max_eq_right (sub_nonpos.mpr hx)
  have hc := contW hta.1
  have he := eqOn_Icc_of_ae_eq (volume : Measure ℝ) pi_pos.ne hbc
    ((hc.norm.sub continuous_const).max continuous_const).continuousOn continuousOn_const
    ⟨le_rfl, pi_pos.le⟩
  have hbound : ‖W t 0‖ ≤ (B : ℝ) := by
    change max (‖W t 0‖ - (B : ℝ)) 0 = 0 at he
    apply sub_nonpos.mp
    calc
      ‖W t 0‖ - (B : ℝ) ≤ max (‖W t 0‖ - (B : ℝ)) 0 := le_max_left _ _
      _ = 0 := he
  have hn := grows N hta.1 (hta.2.le.trans (min_le_right _ _))
  have hN' := (div_lt_iff₀ (exp_pos (-1))).mp hN
  linarith

end NeumannHeat

open NeumannHeat Set MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_159878.main := by
  refine ⟨U, W, X, ?_, contU.mono (fun p hp => ⟨hp.1.1, mem_univ p.2⟩), ?_, unbounded_W⟩
  · refine ⟨⟨energy_U, energy_X, ?_⟩, energy_W, Eventually.of_forall weak_U_t, weak_heat⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with t ht
    exact weak_U_x ht.1.le
  · exact memLp_top_of_bound (measU.comp (by fun_prop : Measurable (fun x : ℝ => ((0 : ℝ), x)))).aestronglyMeasurable
      _ (Eventually.of_forall (U_bdd le_rfl))

