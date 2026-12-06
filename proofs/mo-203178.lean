import OMAStatements.S_mo_203178

open Finset MeasureTheory OMA.S_mo_203178

private lemma exp_neg_le_half {a : ℝ} (ha : 1 ≤ a) : Real.exp (-a) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : Real.exp (-a) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg 1] at h2
  have h3 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  linarith

private lemma trace_one {a : ℝ} (ha : 1 ≤ a) {u : ℝ → ℝ} (hu : regular u) :
    ends a (u 0) (u 1) ≤ 8 * bulk a u := by
  have ha0 : 0 < a := by linarith
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hcont_u : Continuous u := hu.continuous
  have hcont_du : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have hbulk_int : IntervalIntegrable (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) volume 0 1 :=
    ((hcont_du.pow 2).add ((continuous_const.mul hcont_u).pow 2)).intervalIntegrable 0 1
  let f1 : ℝ → ℝ := fun t => Real.exp (a * (t - 1)) * (u t) ^ 2
  let g1 : ℝ → ℝ := fun t =>
    Real.exp (a * (t - 1)) * (a * (u t) ^ 2 + 2 * u t * deriv u t)
  have hf1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f1 (g1 t) t := by
    intro t _
    have hlin : HasDerivAt (fun s => a * (s - 1)) a t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul a
    have hexp : HasDerivAt (fun s => Real.exp (a * (s - 1))) (Real.exp (a * (t - 1)) * a) t :=
      hlin.exp
    have hu2 : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * deriv u t) t :=
      ((hdiff t).hasDerivAt.pow 2).congr_deriv (by ring)
    exact (hexp.mul hu2).congr_deriv (by dsimp [g1]; ring)
  have hg1_int : IntervalIntegrable g1 volume 0 1 := by
    have hc : Continuous g1 :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        ((continuous_const.mul (hcont_u.pow 2)).add
          ((continuous_const.mul hcont_u).mul hcont_du))
    exact hc.intervalIntegrable 0 1
  have hint1 : ∫ t in (0 : ℝ)..1, g1 t = (u 1) ^ 2 - Real.exp (-a) * (u 0) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf1 hg1_int]
    dsimp [f1]
    simp
  have hle1 : a * ((u 1) ^ 2 - Real.exp (-a) * (u 0) ^ 2) ≤ 2 * bulk a u := by
    rw [← hint1, ← intervalIntegral.integral_const_mul]
    unfold bulk
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hg1_int.const_mul a)
      (hbulk_int.const_mul 2) fun t ht => ?_
    have hexp_le : Real.exp (a * (t - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht.1, ht.2]
    have hexp_pos : 0 ≤ Real.exp (a * (t - 1)) := (Real.exp_pos _).le
    have hquad : a * (a * (u t) ^ 2 + 2 * u t * deriv u t) ≤
        2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := by
      nlinarith [sq_nonneg (deriv u t - a * u t), sq_nonneg (deriv u t)]
    have hnn : 0 ≤ 2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := by positivity
    dsimp [g1]
    calc a * (Real.exp (a * (t - 1)) * (a * (u t) ^ 2 + 2 * u t * deriv u t))
        = Real.exp (a * (t - 1)) * (a * (a * (u t) ^ 2 + 2 * u t * deriv u t)) := by ring
      _ ≤ Real.exp (a * (t - 1)) * (2 * ((deriv u t) ^ 2 + (a * u t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hquad hexp_pos
      _ ≤ 1 * (2 * ((deriv u t) ^ 2 + (a * u t) ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_le hnn
      _ = 2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := one_mul _
  let f2 : ℝ → ℝ := fun t => -(Real.exp (-a * t) * (u t) ^ 2)
  let g2 : ℝ → ℝ := fun t =>
    Real.exp (-a * t) * (a * (u t) ^ 2 - 2 * u t * deriv u t)
  have hf2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f2 (g2 t) t := by
    intro t _
    have hlin : HasDerivAt (fun s => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have hexp : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t :=
      hlin.exp
    have hu2 : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * deriv u t) t :=
      ((hdiff t).hasDerivAt.pow 2).congr_deriv (by ring)
    exact ((hexp.mul hu2).neg).congr_deriv (by dsimp [g2]; ring)
  have hg2_int : IntervalIntegrable g2 volume 0 1 := by
    have hc : Continuous g2 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul (hcont_u.pow 2)).sub
          ((continuous_const.mul hcont_u).mul hcont_du))
    exact hc.intervalIntegrable 0 1
  have hint2 : ∫ t in (0 : ℝ)..1, g2 t = (u 0) ^ 2 - Real.exp (-a) * (u 1) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf2 hg2_int]
    dsimp [f2]
    simp; ring
  have hle2 : a * ((u 0) ^ 2 - Real.exp (-a) * (u 1) ^ 2) ≤ 2 * bulk a u := by
    rw [← hint2, ← intervalIntegral.integral_const_mul]
    unfold bulk
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hg2_int.const_mul a)
      (hbulk_int.const_mul 2) fun t ht => ?_
    have hexp_le : Real.exp (-a * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [ht.1, ht.2]
    have hexp_pos : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
    have hquad : a * (a * (u t) ^ 2 - 2 * u t * deriv u t) ≤
        2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := by
      nlinarith [sq_nonneg (deriv u t + a * u t), sq_nonneg (deriv u t)]
    have hnn : 0 ≤ 2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := by positivity
    dsimp [g2]
    calc a * (Real.exp (-a * t) * (a * (u t) ^ 2 - 2 * u t * deriv u t))
        = Real.exp (-a * t) * (a * (a * (u t) ^ 2 - 2 * u t * deriv u t)) := by ring
      _ ≤ Real.exp (-a * t) * (2 * ((deriv u t) ^ 2 + (a * u t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hquad hexp_pos
      _ ≤ 1 * (2 * ((deriv u t) ^ 2 + (a * u t) ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_le hnn
      _ = 2 * ((deriv u t) ^ 2 + (a * u t) ^ 2) := one_mul _
  have hexp_half : Real.exp (-a) ≤ 1 / 2 := exp_neg_le_half ha
  unfold ends
  have hsum : a * (1 - Real.exp (-a)) * ((u 0) ^ 2 + (u 1) ^ 2) ≤ 4 * bulk a u := by
    linarith
  have h12 : (1 / 2 : ℝ) * (a * ((u 0) ^ 2 + (u 1) ^ 2)) ≤
      a * (1 - Real.exp (-a)) * ((u 0) ^ 2 + (u 1) ^ 2) := by
    have hsq : 0 ≤ a * ((u 0) ^ 2 + (u 1) ^ 2) := by positivity
    nlinarith
  linarith

private lemma ext_one {a : ℝ} (ha : 1 ≤ a) (x y : ℝ) :
    ∃ u : ℝ → ℝ, (regular u ∧ u 0 = x ∧ u 1 = y) ∧ bulk a u ≤ 8 * ends a x y := by
  have ha0 : 0 < a := by linarith
  let u : ℝ → ℝ := fun t =>
    x * (1 - t) * Real.exp (-a * t) + y * t * Real.exp (-a * (1 - t))
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold regular
    fun_prop
  · dsimp [u]; simp
  · dsimp [u]; simp
  · have hdu : ∀ t : ℝ, deriv u t =
        -x * (1 + a * (1 - t)) * Real.exp (-a * t) +
        y * (1 + a * t) * Real.exp (-a * (1 - t)) := by
      intro t
      have h1 : HasDerivAt (fun s => x * (1 - s)) (-x) t :=
        (((hasDerivAt_id t).const_sub 1).const_mul x).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-a)).exp
      have h3 : HasDerivAt (fun s => y * s) y t := by
        simpa using (hasDerivAt_id t).const_mul y
      have h4 : HasDerivAt (fun s => Real.exp (-a * (1 - s))) (Real.exp (-a * (1 - t)) * a) t := by
        have hlin : HasDerivAt (fun s => -a * (1 - s)) a t :=
          (((hasDerivAt_id t).const_sub 1).const_mul (-a)).congr_deriv (by ring)
        exact hlin.exp
      have htot : HasDerivAt u _ t := (h1.mul h2).add (h3.mul h4)
      rw [htot.deriv]
      ring
    have hint_lhs : IntervalIntegrable (fun t => (deriv u t) ^ 2 + (a * u t) ^ 2) volume 0 1 := by
      have hreg : ContDiff ℝ 1 u := by fun_prop
      exact ((hreg.continuous_deriv (by norm_num)).pow 2 |>.add
        ((continuous_const.mul hreg.continuous).pow 2)).intervalIntegrable 0 1
    let rhs : ℝ → ℝ := fun t =>
      10 * a ^ 2 * (x ^ 2 * Real.exp (-2 * a * t) + y ^ 2 * Real.exp (-2 * a * (1 - t)))
    have hint_rhs : IntervalIntegrable rhs volume 0 1 := by
      have hc : Continuous rhs := by fun_prop
      exact hc.intervalIntegrable 0 1
    have hmono : bulk a u ≤ ∫ t in (0 : ℝ)..1, rhs t := by
      unfold bulk
      refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs fun t ht => ?_
      rw [hdu t]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hsq_exp1 : (Real.exp (-a * t)) ^ 2 = Real.exp (-2 * a * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq_exp2 : (Real.exp (-a * (1 - t))) ^ 2 = Real.exp (-2 * a * (1 - t)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hc1 : (1 + a * (1 - t)) ^ 2 ≤ 4 * a ^ 2 := by
        have h1 : 0 ≤ 1 + a * (1 - t) := by nlinarith
        have h2 : 1 + a * (1 - t) ≤ 2 * a := by nlinarith
        nlinarith
      have hc2 : (1 + a * t) ^ 2 ≤ 4 * a ^ 2 := by
        have h1 : 0 ≤ 1 + a * t := by nlinarith
        have h2 : 1 + a * t ≤ 2 * a := by nlinarith
        nlinarith
      have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have hdu_sq :
          (-x * (1 + a * (1 - t)) * Real.exp (-a * t) +
            y * (1 + a * t) * Real.exp (-a * (1 - t))) ^ 2 ≤
          8 * a ^ 2 * (x ^ 2 * Real.exp (-2 * a * t) + y ^ 2 * Real.exp (-2 * a * (1 - t))) := by
        have h2ab : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
          nlinarith [sq_nonneg (p - q)]
        have hstep := h2ab (-x * (1 + a * (1 - t)) * Real.exp (-a * t))
          (y * (1 + a * t) * Real.exp (-a * (1 - t)))
        have hp : (-x * (1 + a * (1 - t)) * Real.exp (-a * t)) ^ 2 =
            x ^ 2 * (1 + a * (1 - t)) ^ 2 * Real.exp (-2 * a * t) := by
          rw [← hsq_exp1]; ring
        have hq : (y * (1 + a * t) * Real.exp (-a * (1 - t))) ^ 2 =
            y ^ 2 * (1 + a * t) ^ 2 * Real.exp (-2 * a * (1 - t)) := by
          rw [← hsq_exp2]; ring
        rw [hp, hq] at hstep
        have he1 : 0 ≤ x ^ 2 * Real.exp (-2 * a * t) := by positivity
        have he2 : 0 ≤ y ^ 2 * Real.exp (-2 * a * (1 - t)) := by positivity
        nlinarith
      have hu_sq : (a * u t) ^ 2 ≤
          2 * a ^ 2 * (x ^ 2 * Real.exp (-2 * a * t) + y ^ 2 * Real.exp (-2 * a * (1 - t))) := by
        have h2ab : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
          nlinarith [sq_nonneg (p - q)]
        have hstep := h2ab (a * (x * (1 - t) * Real.exp (-a * t)))
          (a * (y * t * Real.exp (-a * (1 - t))))
        have hrew : a * u t = a * (x * (1 - t) * Real.exp (-a * t)) +
            a * (y * t * Real.exp (-a * (1 - t))) := by dsimp [u]; ring
        rw [hrew]
        have hp : (a * (x * (1 - t) * Real.exp (-a * t))) ^ 2 =
            a ^ 2 * x ^ 2 * (1 - t) ^ 2 * Real.exp (-2 * a * t) := by
          rw [← hsq_exp1]; ring
        have hq : (a * (y * t * Real.exp (-a * (1 - t)))) ^ 2 =
            a ^ 2 * y ^ 2 * t ^ 2 * Real.exp (-2 * a * (1 - t)) := by
          rw [← hsq_exp2]; ring
        rw [hp, hq] at hstep
        have he1 : 0 ≤ a ^ 2 * x ^ 2 * Real.exp (-2 * a * t) := by positivity
        have he2 : 0 ≤ a ^ 2 * y ^ 2 * Real.exp (-2 * a * (1 - t)) := by positivity
        nlinarith
      dsimp [rhs]
      linarith
    have hint_e1 : ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t) ≤ 1 / (2 * a) := by
      have hf : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => -Real.exp (-2 * a * s) / (2 * a)) (Real.exp (-2 * a * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun s => -2 * a * s) (-2 * a) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 * a)
        have h := (hlin.exp.neg).div_const (2 * a)
        refine h.congr_deriv ?_
        have hne : (2 * a : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff hne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      simp only [mul_zero, Real.exp_zero, mul_one, neg_div]
      have hpos : 0 ≤ Real.exp (-2 * a) / (2 * a) := by positivity
      linarith
    have hint_e2 : ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t)) ≤ 1 / (2 * a) := by
      have hf : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => Real.exp (-2 * a * (1 - s)) / (2 * a))
            (Real.exp (-2 * a * (1 - t))) t := by
        intro t _
        have hlin : HasDerivAt (fun s => -2 * a * (1 - s)) (2 * a) t :=
          (((hasDerivAt_id t).const_sub 1).const_mul (-2 * a)).congr_deriv (by ring)
        have h := hlin.exp.div_const (2 * a)
        refine h.congr_deriv ?_
        have hne : (2 * a : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
      have hpos : 0 ≤ Real.exp (-2 * a) / (2 * a) := by positivity
      linarith
    have hrhs_eval : ∫ t in (0 : ℝ)..1, rhs t ≤ 5 * ends a x y := by
      have h1 : IntervalIntegrable (fun t => x ^ 2 * Real.exp (-2 * a * t)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun t => y ^ 2 * Real.exp (-2 * a * (1 - t))) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      dsimp [rhs]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hle : x ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t)) +
          y ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t))) ≤
          x ^ 2 * (1 / (2 * a)) + y ^ 2 * (1 / (2 * a)) := by
        gcongr
      have hmul : 10 * a ^ 2 * (x ^ 2 * (1 / (2 * a)) + y ^ 2 * (1 / (2 * a))) =
          5 * ends a x y := by
        unfold ends
        field_simp; ring
      calc 10 * a ^ 2 * (x ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t)) +
            y ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t))))
          ≤ 10 * a ^ 2 * (x ^ 2 * (1 / (2 * a)) + y ^ 2 * (1 / (2 * a))) := by
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 5 * ends a x y := hmul
    have hends_nn : 0 ≤ ends a x y := by unfold ends; positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨8, by norm_num, fun n a ha => ⟨?_, ?_⟩⟩
  · intro u hu
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => trace_one (ha j) (hu j)
  · intro x y
    choose u hu_reg hu_bound using fun j => ext_one (ha j) (x j) (y j)
    refine ⟨u, hu_reg, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hu_bound j
