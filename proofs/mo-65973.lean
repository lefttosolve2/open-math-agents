import OMAStatements.S_mo_65973

namespace OMA.P_mo_65973

open OMA.S_mo_65973

/-- Partial sum `∑_{j=0}^{m} (-u)^j / j!` of `exp (-u)`. -/
noncomputable def expNegPoly (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) * u ^ j

lemma expNegPoly_zero_at_zero (m : ℕ) : expNegPoly m 0 = 1 := by
  unfold expNegPoly
  rw [Finset.sum_range_succ']
  simp

lemma hasDerivAt_expNegPoly_succ (m : ℕ) (u : ℝ) :
    HasDerivAt (expNegPoly (m + 1)) (-expNegPoly m u) u := by
  have hfn : expNegPoly (m + 1) =
      fun x => (1 : ℝ) + ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * x ^ (j + 1) := by
    ext x
    unfold expNegPoly
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hfn]
  have hsum : HasDerivAt
      (fun x => ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * x ^ (j + 1))
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * (((j + 1 : ℕ) : ℝ) * u ^ j)) u := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    simpa [mul_assoc] using
      ((hasDerivAt_pow (j + 1) u).const_mul
        ((-1 : ℝ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)))
  have htot := (hasDerivAt_const u (1 : ℝ)).fun_add hsum
  refine htot.congr_deriv ?_
  rw [zero_add]
  unfold expNegPoly
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hjne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_succ, hfac]
  field_simp [hjne]

/-- Alternating Taylor inequalities: for all `u ≥ 0`,
`expNegPoly (2 * k + 1) u ≤ exp (-u) ≤ expNegPoly (2 * k) u`. -/
lemma exp_neg_bounds (k : ℕ) :
    (∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ expNegPoly (2 * k) u) ∧
    (∀ u : ℝ, 0 ≤ u → expNegPoly (2 * k + 1) u ≤ Real.exp (-u)) := by
  induction k with
  | zero =>
    constructor
    · intro u hu
      have h0 : expNegPoly (2 * 0) u = 1 := by simp [expNegPoly]
      rw [h0]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · intro u hu
      have hdiff : ∀ x ∈ Set.Ici (0 : ℝ),
          0 ≤ deriv (fun t => Real.exp (-t) - expNegPoly 1 t) x := by
        intro x hx
        have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have hd2 : HasDerivAt (expNegPoly 1) (-expNegPoly 0 x) x :=
          hasDerivAt_expNegPoly_succ 0 x
        rw [(hd1.fun_sub hd2).deriv]
        have h0 : expNegPoly 0 x = 1 := by simp [expNegPoly]
        rw [h0]
        have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hx])
        linarith
      have hcont : ContinuousOn (fun t => Real.exp (-t) - expNegPoly 1 t) (Set.Ici 0) := by
        refine (Real.continuous_exp.comp continuous_neg).continuousOn.sub ?_
        unfold expNegPoly
        exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)).continuousOn
      have hdiffon : DifferentiableOn ℝ (fun t => Real.exp (-t) - expNegPoly 1 t) (interior (Set.Ici 0)) := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        have hd2 : HasDerivAt (expNegPoly 1) (-expNegPoly 0 x) x :=
          hasDerivAt_expNegPoly_succ 0 x
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      have hmono : MonotoneOn (fun t => Real.exp (-t) - expNegPoly 1 t) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiffon
          (fun x hx => hdiff x (interior_subset hx))
      have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu
      simp only [neg_zero, Real.exp_zero, expNegPoly_zero_at_zero, sub_self] at h0
      linarith
  | succ k ih =>
    have hupper : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ expNegPoly (2 * k + 2) u := by
      intro u hu
      have hdiff : ∀ x ∈ Set.Ici (0 : ℝ),
          0 ≤ deriv (fun t => expNegPoly (2 * k + 2) t - Real.exp (-t)) x := by
        intro x hx
        have hd1 : HasDerivAt (expNegPoly (2 * k + 2)) (-expNegPoly (2 * k + 1) x) x :=
          hasDerivAt_expNegPoly_succ (2 * k + 1) x
        have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        rw [(hd1.fun_sub hd2).deriv]
        have hle := ih.2 x (Set.mem_Ici.mp hx)
        linarith
      have hcont : ContinuousOn (fun t => expNegPoly (2 * k + 2) t - Real.exp (-t)) (Set.Ici 0) := by
        refine ContinuousOn.sub ?_ (Real.continuous_exp.comp continuous_neg).continuousOn
        unfold expNegPoly
        exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)).continuousOn
      have hdiffon : DifferentiableOn ℝ (fun t => expNegPoly (2 * k + 2) t - Real.exp (-t))
          (interior (Set.Ici 0)) := by
        intro x _
        have hd1 := hasDerivAt_expNegPoly_succ (2 * k + 1) x
        have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_neg x).exp
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiffon
        (fun x hx => hdiff x (interior_subset hx))
      have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu
      simp only [neg_zero, Real.exp_zero, expNegPoly_zero_at_zero, sub_self] at h0
      linarith
    refine ⟨by simpa [Nat.mul_succ] using hupper, ?_⟩
    intro u hu
    have hdiff : ∀ x ∈ Set.Ici (0 : ℝ),
        0 ≤ deriv (fun t => Real.exp (-t) - expNegPoly (2 * k + 3) t) x := by
      intro x hx
      have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hd2 : HasDerivAt (expNegPoly (2 * k + 3)) (-expNegPoly (2 * k + 2) x) x :=
        hasDerivAt_expNegPoly_succ (2 * k + 2) x
      rw [(hd1.fun_sub hd2).deriv]
      have hle := hupper x (Set.mem_Ici.mp hx)
      linarith
    have hcont : ContinuousOn (fun t => Real.exp (-t) - expNegPoly (2 * k + 3) t) (Set.Ici 0) := by
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.sub ?_
      unfold expNegPoly
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)).continuousOn
    have hdiffon : DifferentiableOn ℝ (fun t => Real.exp (-t) - expNegPoly (2 * k + 3) t)
        (interior (Set.Ici 0)) := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hd2 := hasDerivAt_expNegPoly_succ (2 * k + 2) x
      exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiffon
      (fun x hx => hdiff x (interior_subset hx))
    have h0 := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hu) hu
    simp only [neg_zero, Real.exp_zero, expNegPoly_zero_at_zero, sub_self] at h0
    have hgoal : expNegPoly (2 * k + 3) u ≤ Real.exp (-u) := by linarith
    simpa [Nat.mul_succ] using hgoal

lemma integral_exp_neg_sq_div_two_gt :
    (239 : ℝ) / 100 < ∫ t in (-2 : ℝ)..2, Real.exp (-(t ^ 2) / 2) := by
  have hle : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      expNegPoly 7 (t ^ 2 / 2) ≤ Real.exp (-(t ^ 2) / 2) := by
    intro t _
    have h := (exp_neg_bounds 3).2 (t ^ 2 / 2) (by positivity)
    simpa [neg_div] using h
  have hint1 : IntervalIntegrable (fun t : ℝ => expNegPoly 7 (t ^ 2 / 2)) MeasureTheory.volume (-2) 2 := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold expNegPoly
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (((continuous_pow 2).div_const 2).pow j)
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) MeasureTheory.volume (-2) 2 :=
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).intervalIntegrable _ _
  have hmono : ∫ t in (-2 : ℝ)..2, expNegPoly 7 (t ^ 2 / 2) ≤
      ∫ t in (-2 : ℝ)..2, Real.exp (-(t ^ 2) / 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 hle
  have hval : ∫ t in (-2 : ℝ)..2, expNegPoly 7 (t ^ 2 / 2) =
      ∑ j ∈ Finset.range 8,
        ((-1 : ℝ) ^ j / ((Nat.factorial j : ℝ) * (2 : ℝ) ^ j)) *
          ((2 : ℝ) ^ (2 * j + 1) - (-2 : ℝ) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ) := by
    have hrew : (fun t : ℝ => expNegPoly 7 (t ^ 2 / 2)) =
        fun t => ∑ j ∈ Finset.range 8,
          ((-1 : ℝ) ^ j / ((Nat.factorial j : ℝ) * (2 : ℝ) ^ j)) * t ^ (2 * j) := by
      ext t
      unfold expNegPoly
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, ← pow_mul, div_mul_div_comm]
      ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      ring
    · intro j _
      exact (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable _ _
  have hnum : (239 : ℝ) / 100 < ∫ t in (-2 : ℝ)..2, expNegPoly 7 (t ^ 2 / 2) := by
    rw [hval]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma nominalConfidence_two_gt : (19 : ℝ) / 20 < nominalConfidence 2 := by
  unfold nominalConfidence
  rw [intervalIntegral.integral_const_mul]
  have hpi : Real.pi < (315 : ℝ) / 100 := by
    have h := Real.pi_lt_d2
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < (251 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hint := integral_exp_neg_sq_div_two_gt
  rw [inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
  nlinarith

lemma wilsonCCLower_one_one_two_gt : (1 : ℝ) / 20 < wilsonCCLower 1 1 2 := by
  unfold wilsonCCLower
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
  have hrad : (2 : ℝ) ^ 2 - 2 - 1 + 4 * 1 * (1 * (1 - 1) + 1) = 5 := by norm_num
  rw [hrad]
  have hsq5 : Real.sqrt 5 < (9 : ℝ) / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt : (1 : ℝ) / 20 < (2 * 1 + 2 ^ 2 - 1 - 2 * Real.sqrt 5) / (2 * (1 + 2 ^ 2)) := by
    linarith
  exact lt_of_lt_of_le hlt (le_max_right _ _)

lemma wilsonCCLower_one_zero_two : wilsonCCLower 1 0 2 = 0 := by
  unfold wilsonCCLower
  simp

lemma wilsonCCUpper_one_zero_two_ge : (1 : ℝ) / 20 ≤ wilsonCCUpper 1 0 2 := by
  unfold wilsonCCUpper
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_mul,
    add_zero, div_one, mul_zero]
  refine le_min (by norm_num) ?_
  have hrad : (2 : ℝ) ^ 2 + 2 - 1 = 5 := by norm_num
  rw [hrad]
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

lemma wilsonCCCoverage_one_two_eq : wilsonCCCoverage 1 2 ((1 : ℝ) / 20) = 19 / 20 := by
  unfold wilsonCCCoverage
  have hfilt : ((Finset.range 2).filter
      (fun k => wilsonCCLower 1 k 2 ≤ (1 : ℝ) / 20 ∧ (1 : ℝ) / 20 ≤ wilsonCCUpper 1 k 2)) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hlo, _⟩
      interval_cases k
      · rfl
      · exfalso
        linarith [wilsonCCLower_one_one_two_gt]
    · rintro rfl
      exact ⟨by omega, by rw [wilsonCCLower_one_zero_two]; norm_num, wilsonCCUpper_one_zero_two_ge⟩
  rw [hfilt, Finset.sum_singleton]
  norm_num

end OMA.P_mo_65973

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro hmain
  have h := hmain 1 le_rfl 2 (by norm_num) ((1 : ℝ) / 20) (by norm_num) (by norm_num)
  rw [OMA.P_mo_65973.wilsonCCCoverage_one_two_eq] at h
  linarith [OMA.P_mo_65973.nominalConfidence_two_gt]
