import OMAStatements.S_mo_453908

namespace OMA.P_mo_453908

open OMA.S_mo_453908 Complex Finset MeasureTheory Filter
open scoped Topology

private lemma hasDerivAt_ofReal_cpow {s : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ s) (s * (x : ℂ) ^ (s - 1)) (x : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const (x := (x : ℂ)) (c := s)
      (Or.inl (by simpa using hx))).hasDerivAt
  exact h1.comp_ofReal

private lemma continuousOn_ofReal_cpow {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ s) (Set.Icc 0 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [ContinuousWithinAt, Complex.ofReal_zero, Complex.zero_cpow (by intro h; rw [h, Complex.zero_re] at hs; linarith)]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hpow_tend : Tendsto (fun t : ℝ => t ^ s.re) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const (0 : ℝ) s.re (Or.inr hs.le)).continuousWithinAt (s := Set.Ioi 0)
      rw [ContinuousWithinAt, Real.zero_rpow hs.ne'] at h
      exact h
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpow_tend ε hε
    refine ⟨δ, hδ_pos, fun t ht htdist => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [dist_zero_right, Complex.ofReal_zero,
        Complex.zero_cpow (by intro h; rw [h, Complex.zero_re] at hs; linarith), norm_zero]
      exact hε
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rw [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hlt := hδ ht_pos htdist
      rwa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)] at hlt
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    exact (hasDerivAt_ofReal_cpow (s := s) hx_pos).continuousAt.continuousWithinAt

private lemma intervalIntegrable_cpow_sub_one {s : ℂ} (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 1 := by
  have hint_real : IntervalIntegrable (fun x : ℝ => x ^ (s.re - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_real ⊢
  refine Integrable.mono' hint_real ?_ ?_
  · have hmeas : Measurable (fun x : ℝ => (x : ℂ) ^ (s - 1)) :=
      (Complex.continuous_ofReal.measurable).pow_const (s - 1)
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]

private lemma intervalIntegrable_cpow_mul {s : ℂ} (hs : 0 < s.re) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * g x) volume 0 1 := by
  have h1 := intervalIntegrable_cpow_sub_one hs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.mono' (h1.norm.const_mul (max C 0)) ?_ ?_
  · have hmeas_g : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 1)) :=
      (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact h1.aestronglyMeasurable.mul hmeas_g
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hC x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)) (norm_nonneg _)

private lemma beta_integral_poly (m : ℕ) :
    ∀ s : ℂ, 0 < s.re →
      ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ m =
        (m.factorial : ℂ) / ∏ j ∈ range (m + 1), (s + (j : ℂ)) := by
  induction m with
  | zero =>
    intro s hs
    have hs_ne : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
      Finset.prod_range_one, Nat.cast_zero, add_zero]
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := by
      intro x hx
      have h := (hasDerivAt_ofReal_cpow (s := s) hx.1).div_const s
      simpa [mul_div_cancel_left₀ _ hs_ne] using h
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ s / s) (Set.Icc 0 1) :=
      (continuousOn_ofReal_cpow hs).div_const s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      (intervalIntegrable_cpow_sub_one hs)]
    simp [Complex.zero_cpow hs_ne, Complex.one_cpow]
  | succ m ih =>
    intro s hs
    have hs_ne : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : 0 < (s + 1).re := by simp; linarith
    let F : ℝ → ℂ := fun t => (t : ℂ) ^ s * (1 - (t : ℂ)) ^ (m + 1)
    let f : ℝ → ℂ := fun t =>
      s * ((t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ (m + 1)) -
        ((m + 1 : ℕ) : ℂ) * ((t : ℂ) ^ ((s + 1) - 1) * (1 - (t : ℂ)) ^ m)
    have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
      (continuousOn_ofReal_cpow hs).mul
        ((continuous_const.sub Complex.continuous_ofReal).pow (m + 1)).continuousOn
    have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f x) x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
        hasDerivAt_ofReal_cpow hx.1
      have h2 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (1 - (x : ℂ)) ^ m * (-1)) x := by
        have h2c : HasDerivAt (fun z : ℂ => (1 - z) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (1 - (x : ℂ)) ^ m * (-1)) (x : ℂ) := by
          have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) (x : ℂ) :=
            (hasDerivAt_id (x : ℂ)).const_sub 1
          have hpow := hsub.fun_pow (m + 1)
          have heq : ((m + 1 : ℕ) : ℂ) * (1 - (x : ℂ)) ^ (m + 1 - 1) * (-1) =
              ((m + 1 : ℕ) : ℂ) * (1 - (x : ℂ)) ^ m * (-1) := by
            rw [Nat.add_sub_cancel]
          rwa [heq] at hpow
        exact h2c.comp_ofReal
      have hprod := h1.fun_mul h2
      have hder : s * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (m + 1) +
          (x : ℂ) ^ s * (((m + 1 : ℕ) : ℂ) * (1 - (x : ℂ)) ^ m * (-1)) = f x := by
        dsimp only [f]
        have hpow : (x : ℂ) ^ ((s + 1) - 1) = (x : ℂ) ^ s := by ring_nf
        rw [hpow]
        ring
      exact hder ▸ hprod
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ (m + 1)) volume 0 1 :=
      intervalIntegrable_cpow_mul hs _
        ((continuous_const.sub Complex.continuous_ofReal).pow (m + 1)).continuousOn
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (t : ℂ) ^ ((s + 1) - 1) * (1 - (t : ℂ)) ^ m) volume 0 1 :=
      intervalIntegrable_cpow_mul hs1 _
        ((continuous_const.sub Complex.continuous_ofReal).pow m).continuousOn
    have hint_f : IntervalIntegrable f volume 0 1 :=
      (hint1.const_mul s).sub (hint2.const_mul ((m + 1 : ℕ) : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint_f
    have hF10 : F 1 - F 0 = 0 := by
      simp [F, Complex.zero_cpow hs_ne]
    rw [hF10] at hftc
    have hsplit : ∫ t : ℝ in (0 : ℝ)..1, f t =
        s * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ (m + 1)) -
        ((m + 1 : ℕ) : ℂ) * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ ((s + 1) - 1) * (1 - (t : ℂ)) ^ m) := by
      dsimp only [f]
      rw [intervalIntegral.integral_sub (hint1.const_mul s) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit, sub_eq_zero] at hftc
    have hih := ih (s + 1) hs1
    rw [hih] at hftc
    have hprod_shift : ∏ j ∈ range (m + 2), (s + (j : ℂ)) =
        s * ∏ j ∈ range (m + 1), (s + 1 + (j : ℂ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_succ, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by ring
    have hfact : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hprod_shift, hfact]
    have hval := congrArg (fun z => z / s) hftc
    rw [mul_div_cancel_left₀ _ hs_ne] at hval
    rw [hval]
    ring

private lemma hasSum_neg_binom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * r ^ n) ((1 - r)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simpa only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one] using
      hasSum_geometric_of_lt_one hr0 hr1
  | succ k ih =>
    have hgeom : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
    have hsum1 : Summable (fun n : ℕ => ‖((n + k).choose k : ℝ) * r ^ n‖) := by
      simpa only [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))] using
        ih.summable
    have hsum2 : Summable (fun n : ℕ => ‖r ^ n‖) := by
      simpa only [Real.norm_of_nonneg (pow_nonneg hr0 _)] using hgeom.summable
    have hprod := hasSum_sum_range_mul_of_summable_norm hsum1 hsum2
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hprod
    have hcoeff : ∀ n : ℕ,
        ∑ i ∈ range (n + 1), (((i + k).choose k : ℝ) * r ^ i) * r ^ (n - i) =
          ((n + (k + 1)).choose (k + 1) : ℝ) * r ^ n := by
      intro n
      have h1 : ∀ i ∈ range (n + 1),
          (((i + k).choose k : ℝ) * r ^ i) * r ^ (n - i) =
            ((i + k).choose k : ℝ) * r ^ n := by
        intro i hi
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      congr 1
      have hnat : ∑ i ∈ range (n + 1), (i + k).choose k = (n + (k + 1)).choose (k + 1) := by
        clear h1
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm,
            show m + 1 + (k + 1) = (m + k + 1) + 1 by omega,
            show m + (k + 1) = m + k + 1 by omega,
            show m + 1 + k = m + k + 1 by omega,
            add_comm]
          exact (Nat.choose_succ_succ (m + k + 1) k).symm
      exact_mod_cast hnat
    simpa only [hcoeff] using hprod

theorem solution : ∀ (s : ℂ) (a : ℝ) (k : ℕ), 0 < s.re →
    transform s a k = ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * k.choose j * scaledLower (s + j) a ∧
    (|a| < ‖s + (k : ℂ) + 1‖ →
      ‖transform s a k‖ ≤ (k.factorial : ℝ) / (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) /
        (1 - |a| / ‖s + (k : ℂ) + 1‖) ^ (k + 1)) := by
  intro s a k hs
  constructor
  · unfold transform scaledLower
    have hexp : ∀ x : ℝ, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (I * a * x) =
        ∑ j ∈ range (k + 1),
          (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((x : ℂ) ^ ((s + (j : ℂ)) - 1) * Complex.exp (I * a * x)) := by
      intro x
      have hbin : (1 - (x : ℂ)) ^ k = ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * (x : ℂ) ^ j := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        ring
      by_cases hx0 : x = 0
      · subst hx0
        rw [hbin, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases j with _ | j
        · simp
        · have hsj_ne : s + ((j + 1 : ℕ) : ℂ) - 1 ≠ 0 := by
            intro h
            have hre := congrArg Complex.re h
            simp at hre
            linarith
          simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_mul,
            Complex.zero_cpow hsj_ne]
      · rw [hbin, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
        have hcpow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ j = (x : ℂ) ^ (s + (j : ℂ) - 1) := by
          rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_ne]
          congr 1
          ring
        calc
          (x : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ j * (k.choose j : ℂ) * (x : ℂ) ^ j) * Complex.exp (I * a * x)
              = (-1 : ℂ) ^ j * (k.choose j : ℂ) * (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ j) * Complex.exp (I * a * x)) := by ring
          _ = (-1 : ℂ) ^ j * (k.choose j : ℂ) * ((x : ℂ) ^ (s + (j : ℂ) - 1) * Complex.exp (I * a * x)) := by rw [hcpow]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
    · intro j _
      have hsj : 0 < (s + (j : ℂ)).re := by simp; linarith
      have hcont_exp : ContinuousOn (fun x : ℝ => Complex.exp (I * (a : ℂ) * (x : ℂ))) (Set.Icc 0 1) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal))).continuousOn
      exact (intervalIntegrable_cpow_mul hsj _ hcont_exp).const_mul _
  · intro ha_lt
    let g : ℕ → ℝ → ℂ := fun n x =>
      ((-(I * (a : ℂ))) ^ n / (n.factorial : ℂ)) * ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (k + n))
    have htrans_eq : transform s a k =
        Complex.exp (I * (a : ℂ)) *
          ∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
            Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ))) := by
      unfold transform
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hexp_mul : Complex.exp (I * (a : ℂ)) * Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ))) =
          Complex.exp (I * (a : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc
        (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (I * (a : ℂ) * (x : ℂ))
            = (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
                (Complex.exp (I * (a : ℂ)) * Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))) := by
                  rw [hexp_mul]
        _ = Complex.exp (I * (a : ℂ)) *
              ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
                Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))) := by ring
    have hseries_int : HasSum (fun n : ℕ => ∫ x : ℝ in (0 : ℝ)..1, g n x)
        (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
          Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))) := by
      have hterm_int : ∀ n : ℕ, IntervalIntegrable (g n) volume 0 1 := fun n =>
        (intervalIntegrable_cpow_mul hs _
          ((continuous_const.sub Complex.continuous_ofReal).pow (k + n)).continuousOn).const_mul _
      have hpw : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
          HasSum (fun n : ℕ => g n x)
            ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))) := by
        intro x _
        have hexp_sum := NormedSpace.expSeries_div_hasSum_exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))
        rw [← Complex.exp_eq_exp_ℂ] at hexp_sum
        have hmul := hexp_sum.mul_left ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k)
        refine hmul.congr_fun fun n => ?_
        dsimp only [g]
        rw [mul_pow, pow_add]
        ring
      have hbound : ∀ n : ℕ, ∫ x : ℝ in Set.Ioc (0 : ℝ) 1, ‖g n x‖ ≤
          (|a| ^ n / (n.factorial : ℝ)) * (∫ x : ℝ in Set.Ioc (0 : ℝ) 1, x ^ (s.re - 1)) := by
        intro n
        have hint_rpow : IntegrableOn (fun x : ℝ => x ^ (s.re - 1)) (Set.Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        have hint_gn : IntegrableOn (fun x : ℝ => ‖g n x‖) (Set.Ioc 0 1) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hterm_int n)).norm
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on hint_gn (hint_rpow.const_mul _) measurableSet_Ioc ?_
        intro x hx
        dsimp only [g]
        have h1x : ‖1 - (x : ℂ)‖ ≤ 1 := by
          have : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]
          linarith [hx.1]
        have hia : ‖-(I * (a : ℂ))‖ = |a| := by
          rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_mul, norm_div, norm_pow, hia, Complex.norm_natCast, norm_mul, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
        have hpow_le : ‖1 - (x : ℂ)‖ ^ (k + n) ≤ 1 := pow_le_one₀ (norm_nonneg _) h1x
        have hcpow_nn : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx.1.le _
        have hcoef_nn : 0 ≤ |a| ^ n / (n.factorial : ℝ) := by positivity
        calc
          |a| ^ n / (n.factorial : ℝ) * (x ^ (s.re - 1) * ‖1 - (x : ℂ)‖ ^ (k + n))
              ≤ |a| ^ n / (n.factorial : ℝ) * (x ^ (s.re - 1) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hcpow_nn) hcoef_nn
          _ = |a| ^ n / (n.factorial : ℝ) * x ^ (s.re - 1) := by rw [mul_one]
      have hsummable_norm : Summable (fun n : ℕ => ∫ x : ℝ in Set.Ioc (0 : ℝ) 1, ‖g n x‖) := by
        have hsum_exp : Summable (fun n : ℕ => (|a| ^ n / (n.factorial : ℝ)) *
            (∫ x : ℝ in Set.Ioc (0 : ℝ) 1, x ^ (s.re - 1))) :=
          (Real.summable_pow_div_factorial |a|).mul_right _
        exact Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
          hbound hsum_exp
      have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm
        (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hterm_int n))
        hsummable_norm
      have hae : (fun x => ∑' n, g n x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
          (fun x => (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hpw x hx).tsum_eq
      rw [MeasureTheory.integral_congr_ae hae] at hhas
      simpa only [intervalIntegral.integral_of_le zero_le_one] using hhas
    have hnorm_trans : ‖transform s a k‖ =
        ‖∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
          Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))‖ := by
      rw [htrans_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    have hsk1_pos : 0 < ‖s + (k : ℂ) + 1‖ := lt_of_le_of_lt (abs_nonneg a) ha_lt
    let r : ℝ := |a| / ‖s + (k : ℂ) + 1‖
    have hr0 : 0 ≤ r := div_nonneg (abs_nonneg a) hsk1_pos.le
    have hr1 : r < 1 := (div_lt_one hsk1_pos).mpr ha_lt
    let B : ℝ := (k.factorial : ℝ) / (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖)
    have hterm_norm : ∀ n : ℕ, ‖∫ x : ℝ in (0 : ℝ)..1, g n x‖ ≤
        B * (((n + k).choose k : ℝ) * r ^ n) := by
      intro n
      have hval : ∫ x : ℝ in (0 : ℝ)..1, g n x =
          ((-(I * (a : ℂ))) ^ n / (n.factorial : ℂ)) *
            (((k + n).factorial : ℂ) / ∏ j ∈ range (k + n + 1), (s + (j : ℂ))) := by
        dsimp only [g]
        rw [intervalIntegral.integral_const_mul, beta_integral_poly (k + n) s hs]
      rw [hval, norm_mul, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_div, Complex.norm_natCast,
        norm_prod]
      have hprod_split : ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖ =
          (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) *
            ∏ m ∈ range n, ‖s + ((k + 1 + m : ℕ) : ℂ)‖ := by
        have heq : k + n + 1 = (k + 1) + n := by omega
        rw [heq, Finset.prod_range_add]
      have htail_ge : ‖s + (k : ℂ) + 1‖ ^ n ≤ ∏ m ∈ range n, ‖s + ((k + 1 + m : ℕ) : ℂ)‖ := by
        calc
          ‖s + (k : ℂ) + 1‖ ^ n = ∏ _m ∈ range n, ‖s + (k : ℂ) + 1‖ := by simp
          _ ≤ ∏ m ∈ range n, ‖s + ((k + 1 + m : ℕ) : ℂ)‖ := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ => ?_
            rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
              Complex.normSq_apply, Complex.normSq_apply]
            have hre1 : (s + (k : ℂ) + 1).re = s.re + k + 1 := by simp
            have him1 : (s + (k : ℂ) + 1).im = s.im := by simp
            have hre2 : (s + ((k + 1 + m : ℕ) : ℂ)).re = s.re + k + 1 + m := by
              push_cast; simp; ring
            have him2 : (s + ((k + 1 + m : ℕ) : ℂ)).im = s.im := by simp
            rw [hre1, him1, hre2, him2]
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith
      have hprod_pos : 0 < ∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖ := by
        refine Finset.prod_pos fun j _ => norm_pos_iff.mpr fun h0 => ?_
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      have hchoose : ((k + n).factorial : ℝ) / (n.factorial : ℝ) =
          (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
        rw [Nat.add_sub_cancel] at hnat
        have hcast : (((n + k).choose k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ)) =
            ((n + k).factorial : ℝ) := by exact_mod_cast hnat
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [add_comm k n]
        field_simp [hfn]
        linarith
      rw [hprod_split]
      have hden_ge : (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ n ≤
          (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ∏ m ∈ range n, ‖s + ((k + 1 + m : ℕ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left htail_ge hprod_pos.le
      have hden_pos : 0 < (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ n :=
        mul_pos hprod_pos (pow_pos hsk1_pos n)
      calc
        |a| ^ n / (n.factorial : ℝ) *
            (((k + n).factorial : ℝ) /
              ((∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ∏ m ∈ range n, ‖s + ((k + 1 + m : ℕ) : ℂ)‖))
            ≤ |a| ^ n / (n.factorial : ℝ) *
              (((k + n).factorial : ℝ) /
                ((∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ n)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_ge
        _ = B * (((n + k).choose k : ℝ) * r ^ n) := by
              dsimp only [B, r]
              rw [div_pow]
              have hlhs : |a| ^ n / (n.factorial : ℝ) *
                  (((k + n).factorial : ℝ) /
                    ((∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ n)) =
                  (((k + n).factorial : ℝ) / (n.factorial : ℝ)) *
                    (|a| ^ n / ((∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ n)) := by
                ring
              rw [hlhs, hchoose]
              ring
    have hsum_rhs : HasSum (fun n : ℕ => B * (((n + k).choose k : ℝ) * r ^ n))
        (B * ((1 - r)⁻¹ ^ (k + 1))) :=
      (hasSum_neg_binom k hr0 hr1).mul_left B
    have hsummable_g : Summable (fun n : ℕ => ‖∫ x : ℝ in (0 : ℝ)..1, g n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hsum_rhs.summable
    have hle_tsum : ‖∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
        Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))‖ ≤
        ∑' n : ℕ, ‖∫ x : ℝ in (0 : ℝ)..1, g n x‖ := by
      rw [← hseries_int.tsum_eq]
      exact norm_tsum_le_tsum_norm hsummable_g
    rw [hnorm_trans]
    calc
      ‖∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
          Complex.exp (-(I * (a : ℂ)) * (1 - (x : ℂ)))‖
          ≤ ∑' n : ℕ, ‖∫ x : ℝ in (0 : ℝ)..1, g n x‖ := hle_tsum
      _ ≤ ∑' n : ℕ, B * (((n + k).choose k : ℝ) * r ^ n) :=
          hsummable_g.tsum_le_tsum hterm_norm hsum_rhs.summable
      _ = B * ((1 - r)⁻¹ ^ (k + 1)) := hsum_rhs.tsum_eq
      _ = (k.factorial : ℝ) / (∏ j ∈ range (k + 1), ‖s + (j : ℂ)‖) /
          (1 - |a| / ‖s + (k : ℂ) + 1‖) ^ (k + 1) := by
            dsimp only [B, r]
            rw [inv_pow, ← div_eq_mul_inv]

end OMA.P_mo_453908

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := OMA.P_mo_453908.solution
