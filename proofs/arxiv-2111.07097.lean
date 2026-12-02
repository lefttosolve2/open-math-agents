import OMAStatements.S_arxiv_2111_07097

namespace Proof_S_arxiv_2111_07097

open Real Set Filter MeasureTheory intervalIntegral Finset
open scoped Topology
open OMA.S_arxiv_2111_07097

/-! Normalized cosine moments satisfy a two-step integration by parts recurrence. -/

noncomputable def mon (d : ℕ) (x : ℝ) : ℝ := x ^ d / d.factorial

lemma q34 (x : ℝ) : mon 0 x = 1 := by simp [mon]

lemma q35 {d : ℕ} (hd : d ≠ 0) : mon d 0 = 0 := by simp [mon, zero_pow hd]

lemma q20 (d : ℕ) (x : ℝ) :
    HasDerivAt (mon (d + 1)) (mon d x) x := by
  have h := (hasDerivAt_pow (d + 1) x).div_const ((d + 1).factorial : ℝ)
  have hv : ((d + 1 : ℕ) : ℝ) * x ^ (d + 1 - 1) / ((d + 1).factorial : ℝ) = mon d x := by
    simp only [mon, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [hv] at h
  exact h

lemma q7 (d : ℕ) : Continuous (mon d) := by unfold mon; fun_prop

noncomputable def q48 (n : ℕ) : ℝ := ∫ x in 0..(Real.pi / 2), cos x ^ (2 * n + 1)

lemma q31 (n : ℕ) : 0 < q48 n := EulerSine.integral_cos_pow_pos _

lemma q55 (n : ℕ) :
    q48 (n + 1) = ((2 * (n : ℝ) + 2) / (2 * n + 3)) * q48 n := by
  unfold q48
  rw [EulerSine.integral_cos_pow_eq, EulerSine.integral_cos_pow_eq]
  have hh : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [hh, integral_sin_pow]
  simp [Nat.cast_add, Nat.cast_mul, add_assoc]
  ring

noncomputable def q2 (k n : ℕ) : ℝ :=
  (∫ x in 0..(Real.pi / 2), mon (2 * k) x * cos x ^ (2 * n + 1)) / q48 n

lemma q36 (n : ℕ) : q2 0 n = 1 := by
  have h : (∫ x in 0..(Real.pi / 2), mon (2 * 0) x * cos x ^ (2 * n + 1)) = q48 n := by
    simp [q34, q48]
  rw [q2, h, div_self (q31 n).ne']

lemma q46 (k n : ℕ) : 0 ≤ q2 k n := by
  refine div_nonneg (integral_nonneg pi_div_two_pos.le fun x hx => ?_) (q31 n).le
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  exact mul_nonneg (div_nonneg (pow_nonneg hx.1 _) (by positivity)) (pow_nonneg hc _)

lemma q56 (q : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sin t * cos t ^ (q + 1))
      ((q + 2 : ℝ) * cos x ^ (q + 2) - (q + 1 : ℝ) * cos x ^ q) x := by
  have h₀ := (hasDerivAt_cos x).fun_pow (q + 1)
  have h := (hasDerivAt_sin x).fun_mul h₀
  have hv : cos x * cos x ^ (q + 1) +
      sin x * (((q + 1 : ℕ) : ℝ) * cos x ^ (q + 1 - 1) * -sin x) =
      (q + 2 : ℝ) * cos x ^ (q + 2) - (q + 1 : ℝ) * cos x ^ q := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show cos x ^ (q + 2) = cos x ^ q * cos x ^ 2 by rw [pow_add], pow_succ]
    linear_combination -(↑q + 1) * cos x ^ q * (sin_sq_add_cos_sq x)
  rw [hv] at h
  exact h

lemma q61 (k q : ℕ) :
    (q + 2 : ℝ) ^ 2 * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
      ((q + 2 : ℝ) * (q + 1)) * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) =
      -(∫ x in 0..(Real.pi / 2), mon k x * cos x ^ (q + 2)) := by
  let a := (q + 2 : ℝ)
  let b := (q + 1 : ℝ)
  let I := ∫ x in 0..(Real.pi / 2), mon (k + 1) x * (sin x * cos x ^ (q + 1))
  have h₁ := integral_mul_deriv_eq_deriv_mul
    (u := mon (k + 2)) (v := fun x => sin x * cos x ^ (q + 1))
    (fun x _ => q20 (k + 1) x) (fun x _ => q56 q x)
    ((q7 _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have hp (d p : ℕ) : Continuous (fun x => mon d x * cos x ^ p) :=
    (q7 _).mul (continuous_cos.pow _)
  have h₁' : a * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
        b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) = -I := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hp _ _).const_mul a |>.intervalIntegrable _ _)
        ((hp _ _).const_mul b |>.intervalIntegrable _ _)]
    convert h₁ using 1
    · apply integral_congr
      intro x _
      dsimp [a, b]
      ring
    · simp [I, Real.sin_zero, Real.cos_pi_div_two]
  have hd (x : ℝ) :
      HasDerivAt (fun t => cos t ^ (q + 2)) (-a * (sin x * cos x ^ (q + 1))) x := by
    have h := (hasDerivAt_cos x).fun_pow (q + 2)
    have hv : ((q + 2 : ℕ) : ℝ) * cos x ^ (q + 2 - 1) * -sin x =
        -a * (sin x * cos x ^ (q + 1)) := by
      rw [show q + 2 - 1 = q + 1 by omega]
      simp only [a, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hv] at h
    exact h
  have h₂ := integral_mul_deriv_eq_deriv_mul
    (fun x _ => q20 k x) (fun x _ => hd x)
    ((q7 _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have h₂' : -a * I = -(∫ x in 0..(Real.pi / 2), mon k x * cos x ^ (q + 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    convert h₂ using 1
    · apply integral_congr
      intro x _
      ring
    · simp [q35 (Nat.succ_ne_zero k), Real.cos_pi_div_two]
  calc
    a ^ 2 * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
        a * b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) =
        a * (a * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
          b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q)) := by ring
    _ = _ := by rw [h₁']; linarith

lemma q83 (k n : ℕ) :
    q2 (k + 1) n =
      q2 (k + 1) (n + 1) + q2 k (n + 1) / (2 * (n : ℝ) + 3) ^ 2 := by
  have h := q61 (2 * k) (2 * n + 1)
  have h₁ : 2 * (k + 1) = 2 * k + 2 := by omega
  have h₂ : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
  have hc : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hb : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hw := (q31 n).ne'
  simp only [q2, h₁, h₂]
  rw [q55]
  push_cast at h
  field_simp
  linear_combination -h


/-! The q8 keeps track of the upper cutoff in each nested sum. -/

noncomputable def d (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

lemma q88 (n : ℕ) : 0 < d n := by unfold d; positivity

lemma q79 (n : ℕ) : d (n + 1) = 2 * (n : ℝ) + 3 := by simp [d, Nat.cast_add]; ring

lemma q26 (m : ℕ) : partialT 0 (m + 1) = partialT 0 m + 1 / d m := by
  simp [partialT, Finset.sum_range_succ, d]

lemma q50 (k m : ℕ) :
    partialT (k + 1) (m + 1) = partialT (k + 1) m + partialT k m / d m ^ 2 := by
  simp [partialT, Finset.sum_range_succ, d]

lemma q62 (k : ℕ) : partialT k 0 = 0 := by
  cases k <;> simp [partialT]

lemma q12 (k : ℕ) (m : ℕ) : 0 ≤ partialT k m := by
  induction k generalizing m with
  | zero =>
    exact Finset.sum_nonneg fun i _ => by positivity
  | succ k ih =>
    exact Finset.sum_nonneg fun i _ => div_nonneg (ih i) (sq_nonneg _)

noncomputable def q8 (k m : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), partialT j (m + 1) * q2 (k - j) m

lemma q51 (k m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k + 1), f j * q2 (k - j) m) =
      (∑ j ∈ range (k + 1), f j * q2 (k - j) (m + 1)) +
      ∑ j ∈ range k, f j / d (m + 1) ^ 2 * q2 (k - (j + 1)) (m + 1) := by
  rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
  simp only [Nat.sub_self, q36, mul_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : k - j = (k - (j + 1)) + 1 := by omega
  nth_rw 1 [he]
  rw [q83, ← q79, ← he]
  ring

lemma q57 (k m : ℕ) :
    q8 k (m + 1) = q8 k m + q2 k (m + 1) / d (m + 1) := by
  unfold q8
  rw [q51 k m, Finset.sum_range_succ'
    (fun j => partialT j (m + 1) * q2 (k - j) (m + 1)) k]
  rw [Finset.sum_range_succ' (fun j => partialT j (m + 1 + 1) * q2 (k - j) (m + 1)) k,
    q26 (m + 1)]
  simp only [Nat.sub_zero, q50 _ (m + 1), add_mul, Finset.sum_add_distrib]
  ring

lemma q37 (k m : ℕ) :
    q8 k m = ∑ j ∈ range (m + 1), q2 k j / d j := by
  induction m with
  | zero =>
    unfold q8
    rw [Finset.sum_range_succ']
    simp only [q50, q26, q62, zero_div, add_zero,
      zero_add, zero_mul, Finset.sum_const_zero, Nat.sub_zero, Finset.sum_range_one]
    ring
  | succ m ih =>
    rw [q57, ih, Finset.sum_range_succ _ (m + 1)]

/-! The binomial series sums the weights multiplying the cosine moments. -/

noncomputable def q16 (n : ℕ) : ℝ := (d n * q48 n)⁻¹

lemma q80 (n : ℕ) : 0 ≤ q16 n :=
  inv_nonneg.mpr (mul_pos (q88 n) (q31 n)).le

lemma q67 (n : ℕ) : q16 n = Ring.choose (- (1 / 2 : ℝ)) n * (-1) ^ n := by
  induction n with
  | zero =>
    have hw : q48 0 = 1 := by simp [q48]
    simp [q16, hw, d]
  | succ n ih =>
    have hc := Ring.choose_smul_choose (- (1 / 2 : ℝ))
      (show n ≤ n + 1 by omega)
    rw [show (n + 1).choose n = n + 1 by
      rw [← Nat.choose_symm (show n ≤ n + 1 by omega)]
      simp, show n + 1 - n = 1 by omega, Ring.choose_one_right] at hc
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hc
    have hstep : q16 (n + 1) = ((2 * (n : ℝ) + 1) / (2 * n + 2)) * q16 n := by
      rw [q16, q16, q79, q55, d]
      have hh := (q31 n).ne'
      field_simp
    have hn : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hs : Ring.choose (-(1 / 2 : ℝ)) (n + 1) =
        -((2 * (n : ℝ) + 1) * Ring.choose (-(1 / 2 : ℝ)) n / (2 * (n : ℝ) + 2)) := by
      calc
        Ring.choose (-(1 / 2 : ℝ)) (n + 1) =
            (-((2 * (n : ℝ) + 1) * Ring.choose (-(1 / 2 : ℝ)) n)) / (2 * (n : ℝ) + 2) := by
          apply (eq_div_iff hn).2
          linear_combination 2 * hc
        _ = _ := neg_div _ _
    rw [hstep, ih, hs, pow_succ' (-1 : ℝ) n]
    ring

lemma q10 {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (Real.pi / 2)) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx₁⟩

lemma q3 {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx₀ (by linarith [pi_pos])

lemma q47 {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    HasSum (fun n => q16 n * cos x ^ (2 * n + 1)) (cos x / sin x) := by
  have hc := q10 hx₀.le hx₁
  have hcl : cos x < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := x) le_rfl hx₁ hx₀
  have hy : |-(cos x ^ 2)| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hy' : -(cos x ^ 2) ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := - (1 / 2 : ℝ))).hasSum hy'
  have hs := q3 hx₀ hx₁
  have hh : (1 + -(cos x ^ 2)) ^ (-(1 / 2 : ℝ)) = (sin x)⁻¹ := by
    rw [← sub_eq_add_neg, ← sin_sq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hs.le]
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, hh] at h
  have he (n : ℕ) :
      cos x * (Ring.choose (-(1 / 2 : ℝ)) n * (-(cos x ^ 2)) ^ n) =
        q16 n * cos x ^ (2 * n + 1) := by
    rw [q67, neg_pow, pow_succ (cos x) (2 * n), pow_mul (cos x) 2]
    ring
  simpa only [he, ← div_eq_mul_inv] using h.mul_left (cos x)

lemma q38 (k n : ℕ) :
    q2 k n / d n =
    ∫ x in 0..(Real.pi / 2), mon (2 * k) x * (q16 n * cos x ^ (2 * n + 1)) := by
  have he (x : ℝ) : mon (2 * k) x * (q16 n * cos x ^ (2 * n + 1)) =
      q16 n * (mon (2 * k) x * cos x ^ (2 * n + 1)) := by ring
  simp_rw [he, intervalIntegral.integral_const_mul, q2, q16]
  ring

noncomputable def cotMoment (k : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon (2 * k) x * (cos x / sin x)

lemma q78 {p : ℕ} (hp : 0 < p) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    mon p x * (cos x / sin x) ≤ (Real.pi / 2) ^ p / (p.factorial : ℝ) := by
  have hs := q3 hx₀ hx₁
  have hx := Real.mul_le_sin hx₀.le hx₁
  have hx' : x / sin x ≤ (Real.pi / 2) := by
    apply (div_le_iff₀ hs).2
    calc
      x = (Real.pi / 2) * (2 / π * x) := by field_simp
      _ ≤ (Real.pi / 2) * sin x := mul_le_mul_of_nonneg_left hx pi_div_two_pos.le
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [mon, pow_succ, pow_succ]
  have hh : x ^ q ≤ (Real.pi / 2) ^ q := pow_le_pow_left₀ hx₀.le hx₁ _
  have hc : 0 ≤ cos x := q10 hx₀.le hx₁
  calc
    x ^ q * x / (q + 1).factorial * (cos x / sin x) =
        (x ^ q * (x / sin x) * cos x) / (q + 1).factorial := by ring
    _ ≤ ((Real.pi / 2) ^ q * (Real.pi / 2)) / (q + 1).factorial := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        x ^ q * (x / sin x) * cos x ≤ x ^ q * (x / sin x) * 1 :=
          mul_le_mul_of_nonneg_left (cos_le_one _) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul hh hx' (by positivity) (by positivity)

lemma q68 {p : ℕ} (hp : 0 < p) :
    IntervalIntegrable (fun x => mon p x * (cos x / sin x)) volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff, uIoc_of_le pi_div_two_pos.le]
  have hm : Measurable (fun x => mon p x * (cos x / sin x)) :=
    (q7 p).measurable.mul (continuous_cos.measurable.div continuous_sin.measurable)
  apply Integrable.mono' (integrable_const ((Real.pi / 2) ^ p / (p.factorial : ℝ))) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := (Real.pi / 2)))] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact q78 hp hx.1 hx.2
  · exact mul_nonneg (div_nonneg (pow_nonneg hx.1.le _) (by positivity))
      (div_nonneg (q10 hx.1.le hx.2) (q3 hx.1 hx.2).le)

lemma q17 {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => ∑ n ∈ range m, q2 k n / d n) atTop (𝓝 (cotMoment k)) := by
  let F : ℕ → ℝ → ℝ := fun m x =>
    ∑ n ∈ range m, mon (2 * k) x * (q16 n * cos x ^ (2 * n + 1))
  have hct (n : ℕ) : Continuous (fun x =>
      mon (2 * k) x * (q16 n * cos x ^ (2 * n + 1))) :=
    (q7 _).mul ((continuous_cos.pow _).const_mul _)
  have hfin (m : ℕ) : Continuous (F m) := by
    exact continuous_finsetSum (range m) fun n _ => hct n
  have hterm (m : ℕ) :
      (∫ x in 0..(Real.pi / 2), F m x) = ∑ n ∈ range m, q2 k n / d n := by
    rw [show F m = _ from rfl, intervalIntegral.integral_finsetSum
      (fun n _ => (hct n).intervalIntegrable _ _)]
    simp_rw [q38]
  simp_rw [← hterm]
  unfold cotMoment
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (Real.pi / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))
  · exact Eventually.of_forall fun m => (hfin m).aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    have hm : 0 ≤ mon (2 * k) x := div_nonneg (pow_nonneg hx.1.le _) (by positivity)
    have hn (n : ℕ) : 0 ≤ mon (2 * k) x * (q16 n * cos x ^ (2 * n + 1)) :=
      mul_nonneg hm (mul_nonneg (q80 n) (pow_nonneg (q10 hx.1.le hx.2) _))
    have hs := (q47 hx.1 hx.2).mul_left (mon (2 * k) x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ => hn n)]
    apply le_trans _ (q78 (by omega) hx.1 hx.2)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ => hn i)
  · exact continuous_const.intervalIntegrable _ _
  · apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    exact ((q47 hx.1 hx.2).mul_left (mon (2 * k) x)).tendsto_sum_nat

/-! The boundary terms vanish as the upper cutoff goes to infinity. -/

lemma q81 (k n : ℕ) :
    q2 (k + 1) n ≤ mon (2 * (k + 1)) (Real.pi / 2) / d (n + 1) := by
  let p := 2 * (k + 1)
  have hp : p = 2 * k + 2 := by dsimp [p]; omega
  have hi : (∫ x in 0..(Real.pi / 2), sin x ^ 2 * cos x ^ (2 * n + 1)) = q48 n / d (n + 1) := by
    have he (x : ℝ) : sin x ^ 2 * cos x ^ (2 * n + 1) =
        cos x ^ (2 * n + 1) - cos x ^ (2 * (n + 1) + 1) := by
      rw [sin_sq, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub ((continuous_cos.fun_pow _).intervalIntegrable _ _)
        ((continuous_cos.fun_pow _).intervalIntegrable _ _)]
    change q48 n - q48 (n + 1) = q48 n / d (n + 1)
    rw [q55, q79]
    have hd : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  change (∫ x in 0..(Real.pi / 2), mon p x * cos x ^ (2 * n + 1)) / q48 n ≤
    mon p (Real.pi / 2) / d (n + 1)
  apply (div_le_iff₀ (q31 n)).2
  rw [div_mul_eq_mul_div, mul_div_assoc, ← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on pi_div_two_pos.le
    (((q7 _).mul (continuous_cos.pow _)).intervalIntegrable _ _)
    ((((continuous_sin.pow _).mul (continuous_cos.pow _)).const_mul _).intervalIntegrable _ _)
  intro x hx
  have hc := q10 hx.1 hx.2
  have hs : 0 ≤ sin x := sin_nonneg_of_mem_Icc ⟨hx.1, by linarith [hx.2, pi_pos]⟩
  change mon p x * cos x ^ (2 * n + 1) ≤ mon p (Real.pi / 2) * (sin x ^ 2 * cos x ^ (2 * n + 1))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
  have hsin : x ≤ (Real.pi / 2) * sin x := calc
    x = (Real.pi / 2) * (2 / π * x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx.1 hx.2) pi_div_two_pos.le
  have hxx : x ^ 2 ≤ (Real.pi / 2) ^ 2 * sin x ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx.1 hsin _
  have hpow := pow_le_pow_left₀ hx.1 hx.2 (2 * k)
  simp only [mon, hp, pow_add]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    x ^ (2 * k) * x ^ 2 ≤ (Real.pi / 2) ^ (2 * k) * ((Real.pi / 2) ^ 2 * sin x ^ 2) :=
      mul_le_mul hpow hxx (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma q58 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma q33 (j m : ℕ) :
    partialT j (m + 1) ≤ ∑ n ∈ range (m + 1), q2 j n / d n := by
  rw [← q37, q8, Finset.sum_range_succ _ j]
  simp only [Nat.sub_self, q36, mul_one]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => mul_nonneg (q12 _ _) (q46 _ _))

lemma q63 (j : ℕ) :
    Tendsto (fun m : ℕ => partialT j (m + 1) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
  cases j with
  | zero =>
    have hd : Tendsto (fun n : ℕ => 1 / d n) atTop (𝓝 0) := by
      simp only [one_div, d]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa only [partialT, d, Function.comp_def, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
      using hd.cesaro.comp (tendsto_add_atTop_nat 1)
  | succ j =>
    have hs := (q17 (k := j + 1) (by omega)).comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun m : ℕ =>
        (∑ n ∈ range (m + 1), q2 (j + 1) n / d n) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hs.mul q58
    refine squeeze_zero (fun m => div_nonneg (q12 _ _) (by positivity)) (fun m => ?_) ht
    exact div_le_div_of_nonneg_right (q33 _ _) (by positivity)

lemma q24 {k j : ℕ} (hj : j < k) :
    Tendsto (fun m : ℕ => partialT j (m + 1) * q2 (k - j) m) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
  let C := mon (2 * (r + 1)) (Real.pi / 2)
  have hC : 0 ≤ C := by dsimp [C, mon]; positivity
  have ht := (q63 j).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero (fun m => mul_nonneg (q12 _ _) (q46 _ _))
    (fun m => ?_) ht
  have hm : q2 (k - j) m ≤ C / ((m : ℝ) + 1) := by
    rw [hr]
    apply (q81 r m).trans
    apply div_le_div_of_nonneg_left hC (by positivity)
    rw [q79]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    partialT j (m + 1) * q2 (k - j) m ≤
        partialT j (m + 1) * (C / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hm (q12 _ _)
    _ = _ := by ring

lemma tendsto_partial_cot {k : ℕ} (hk : 0 < k) :
    Tendsto (partialT k) atTop (𝓝 (cotMoment k)) := by
  have hconv (m : ℕ) :
      (∑ n ∈ range (m + 1), q2 k n / d n) -
        (∑ j ∈ range k, partialT j (m + 1) * q2 (k - j) m) = partialT k (m + 1) := by
    rw [← q37, q8, Finset.sum_range_succ _ k]
    simp [q36]
  have hsum := (q17 hk).comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun m : ℕ => ∑ j ∈ range k, partialT j (m + 1) * q2 (k - j) m)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := range k) (fun j hj => q24 (Finset.mem_range.mp hj))
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Function.comp_def, sub_zero, hconv] using hsum.sub herr

/-! Fourier moments of normalized monomials reduce by integration by parts. -/

noncomputable def q1 (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

lemma q84 (n : ℕ) : 0 < q1 n := by unfold q1; positivity

noncomputable def q4 (p n : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon p x * cos (q1 n * x)

noncomputable def q21 (p n : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon p x * sin (q1 n * x)

lemma q28 (n : ℕ) : q1 n * (Real.pi / 2) = ((n + 1 : ℕ) : ℝ) * π := by
  push_cast
  unfold q1
  ring

lemma q39 (p n : ℕ) :
    q1 n * q4 (p + 1) n = -q21 p n := by
  have hd (x : ℝ) : HasDerivAt (fun t => sin (q1 n * t))
      (q1 n * cos (q1 n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => q1 n * t) (q1 n) x := by
      simpa using (hasDerivAt_id x).const_mul (q1 n)
    have hv := (Real.hasDerivAt_sin (q1 n * x)).comp x hu
    change HasDerivAt (fun t => sin (q1 n * t)) (cos (q1 n * x) * q1 n) x at hv
    rwa [mul_comm (cos (q1 n * x))] at hv
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => q20 p x) (fun x _ => hd x)
    ((q7 _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  simp only [q28, sin_nat_mul_pi, mul_zero, sin_zero, sub_self, zero_sub] at h
  rw [q4, q21, ← intervalIntegral.integral_const_mul]
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  ring

lemma q69 (p n : ℕ) :
    q1 n * q21 (p + 1) n =
      -mon (p + 1) (Real.pi / 2) * (-1) ^ (n + 1) + q4 p n := by
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (q1 n * t))
      (q1 n * sin (q1 n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => q1 n * t) (q1 n) x := by
      simpa using (hasDerivAt_id x).const_mul (q1 n)
    have hv := ((Real.hasDerivAt_cos (q1 n * x)).comp x hu).neg
    change HasDerivAt (fun t => -cos (q1 n * t)) (-(-sin (q1 n * x) * q1 n)) x at hv
    rwa [neg_mul, neg_neg, mul_comm (sin (q1 n * x))] at hv
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => q20 p x) (fun x _ => hd x)
    ((q7 _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  simp only [q28, cos_nat_mul_pi, mul_zero, cos_zero,
    q35 (Nat.succ_ne_zero p), zero_mul, mul_neg, intervalIntegral.integral_neg] at h
  rw [q21, ← intervalIntegral.integral_const_mul]
  have he : (fun x : ℝ => q1 n * (mon (p + 1) x * sin (q1 n * x))) =
      fun x => mon (p + 1) x * (q1 n * sin (q1 n * x)) := by
    funext x
    ring
  rw [he, h, q4]
  ring

lemma q70 (n : ℕ) : q1 n * q21 0 n = 1 - (-1) ^ (n + 1) := by
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (q1 n * t))
      (q1 n * sin (q1 n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => q1 n * t) (q1 n) x := by
      simpa using (hasDerivAt_id x).const_mul (q1 n)
    have hv := ((Real.hasDerivAt_cos (q1 n * x)).comp x hu).neg
    change HasDerivAt (fun t => -cos (q1 n * t)) (-(-sin (q1 n * x) * q1 n)) x at hv
    rwa [neg_mul, neg_neg, mul_comm (sin (q1 n * x))] at hv
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  rw [q21]
  simp only [q34, one_mul, ← intervalIntegral.integral_const_mul]
  rw [h, q28, cos_nat_mul_pi, mul_zero, cos_zero]
  ring

lemma q75 (n : ℕ) :
    q4 1 n = ((-1) ^ (n + 1) - 1) / q1 n ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (q84 n).ne')).2
  have h := congrArg (fun x => q1 n * x) (q39 0 n)
  rw [mul_neg, q70] at h
  linear_combination h

lemma q71 (p n : ℕ) :
    q4 (p + 2) n =
      (mon (p + 1) (Real.pi / 2) * (-1) ^ (n + 1) - q4 p n) / q1 n ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (q84 n).ne')).2
  have h := congrArg (fun x => q1 n * x) (q39 (p + 1) n)
  rw [mul_neg, q69] at h
  linear_combination h

noncomputable def q18 (j n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (2 * j + 1)

lemma q13 {j : ℕ} (hj : 0 < j) : Summable (q18 j) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * j + 1)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * j + 1))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

lemma q86 (j : ℕ) : ∑' n, q18 j n = zetaOdd j := rfl

lemma q40 {j : ℕ} (hj : 0 < j) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n * q18 j n) :=
  (q13 hj).alternating

lemma q59 {j : ℕ} (hj : 0 < j) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * q18 j n = eta j := by
  let f := q18 j
  have hf : Summable f := q13 hj
  have he : Summable (fun n => f (2 * n)) := hf.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have ho : Summable (fun n => f (2 * n + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have hh := (he.hasSum.even_add_odd ho.hasSum).tsum_eq
  have hpow (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  have hpow' (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hpow, one_mul]
  have haf : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * f n)
      ((∑' n, f (2 * n)) - (∑' n, f (2 * n + 1))) := by
    rw [sub_eq_add_neg]
    exact HasSum.even_add_odd (by simpa only [hpow, one_mul] using he.hasSum)
      (by simpa only [hpow', neg_one_mul] using ho.hasSum.neg)
  have hoeq : (∑' n : ℕ, f (2 * n + 1)) =
      (1 / 2 ^ (2 * j + 1)) * zetaOdd j := by
    have hpt (n : ℕ) : f (2 * n + 1) = (1 / 2 ^ (2 * j + 1)) * f n := by
      dsimp [f, q18]
      push_cast
      rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring, mul_pow]
      rw [one_div_mul_one_div]
    simp_rw [hpt, tsum_mul_left]
    rfl
  change (∑' n : ℕ, (-1 : ℝ) ^ n * f n) = _
  rw [haf.tsum_eq, eta, if_neg hj.ne']
  change (∑' n, f n) = _ at hh
  change zetaOdd j = _ at hh
  rw [hoeq] at hh
  rw [hoeq]
  rw [pow_succ (2 : ℝ)] at hh ⊢
  linarith [show (1 / (2 : ℝ) ^ (2 * j)) * zetaOdd j =
    2 * ((1 / ((2 : ℝ) ^ (2 * j) * 2)) * zetaOdd j) by ring]

noncomputable def q32 (k j n : ℕ) : ℝ := q4 (2 * k + 1) n * q18 j n

lemma q72 (j n : ℕ) :
    q32 0 j n = (1 / 4 : ℝ) *
      (((-1 : ℝ) ^ (n + 1) * q18 (j + 1) n) - q18 (j + 1) n) := by
  change q4 1 n * q18 j n = _
  rw [q75]
  simp only [q18, q1]
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
    pow_add _ (2 * j + 1) 2, mul_pow (2 : ℝ)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma q73 (k j n : ℕ) :
    q32 (k + 1) j n = (1 / 4 : ℝ) *
      (mon (2 * (k + 1)) (Real.pi / 2) * ((-1 : ℝ) ^ (n + 1) * q18 (j + 1) n) -
        q32 k (j + 1) n) := by
  have h : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
  have h' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  simp only [q32, h, q71, h', q18, q1]
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
    pow_add _ (2 * j + 1) 2, mul_pow (2 : ℝ)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma q5 (j : ℕ) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * q18 (j + 1) n) := by
  simpa only [pow_succ, mul_neg_one, neg_mul] using (q40 (j := j + 1) (by omega)).neg

lemma q27 (j : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q18 (j + 1) n = -eta (j + 1) := by
  simp only [pow_succ, mul_neg_one, neg_mul, tsum_neg, q59 (show 0 < j + 1 by omega)]

lemma q41 (k j : ℕ) : Summable (q32 k j) := by
  induction k generalizing j with
  | zero =>
    change Summable (fun n => q32 0 j n)
    simp_rw [q72]
    exact ((q5 j).sub (q13 (by omega))).mul_left _
  | succ k ih =>
    change Summable (fun n => q32 (k + 1) j n)
    simp_rw [q73]
    exact (((q5 j).mul_left _).sub (ih (j + 1))).mul_left _

noncomputable def q11 (k j : ℕ) : ℝ := ∑' n, q32 k j n

lemma q64 (j : ℕ) :
    q11 0 j = -(eta (j + 1) + zetaOdd (j + 1)) / 4 := by
  simp_rw [q11, q72, tsum_mul_left,
    (q5 j).tsum_sub (q13 (j := j + 1) (by omega)),
    q27, q86]
  ring

lemma q65 (k j : ℕ) :
    q11 (k + 1) j =
      -(mon (2 * (k + 1)) (Real.pi / 2) * eta (j + 1) + q11 k (j + 1)) / 4 := by
  unfold q11
  simp_rw [q73, tsum_mul_left,
    ((q5 j).mul_left (mon (2 * (k + 1)) (Real.pi / 2))).tsum_sub (q41 k (j + 1)),
    tsum_mul_left, q27]
  ring

lemma q44 (k j : ℕ) :
    q11 k j =
      (∑ i ∈ range (k + 1), (-(1 / 4) : ℝ) ^ (i + 1) *
        mon (2 * (k - i)) (Real.pi / 2) * eta (j + i + 1)) +
      (-(1 / 4) : ℝ) ^ (k + 1) * zetaOdd (j + k + 1) := by
  induction k generalizing j with
  | zero =>
    rw [q64, Finset.sum_range_one]
    simp [q34]
    ring
  | succ k ih =>
    rw [q65, ih (j + 1), Finset.sum_range_succ'
      (fun i => (-(1 / 4) : ℝ) ^ (i + 1) * mon (2 * (k + 1 - i)) (Real.pi / 2) * eta (j + i + 1)) (k + 1)]
    simp only [Nat.sub_zero, Nat.zero_add, Nat.add_zero, pow_one]
    have h (i : ℕ) : (-(1 / 4) : ℝ) ^ (i + 1 + 1) *
        mon (2 * (k + 1 - (i + 1))) (Real.pi / 2) * eta (j + (i + 1) + 1) =
        (-(1 / 4) : ℝ) *
          ((-(1 / 4) : ℝ) ^ (i + 1) * mon (2 * (k - i)) (Real.pi / 2) * eta (j + 1 + i + 1)) := by
      rw [show k + 1 - (i + 1) = k - i by omega,
        show j + (i + 1) + 1 = j + 1 + i + 1 by omega, pow_succ]
      ring
    simp_rw [h]
    rw [← Finset.mul_sum]
    rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega, pow_succ' (-(1 / 4) : ℝ) (k + 1)]
    ring

/-! Apply the logarithm series inside the unit disk, then pass to its boundary. -/

noncomputable def q9 (x : ℝ) : ℂ := Complex.exp ((↑(2 * x) : ℂ) * Complex.I)

noncomputable def q6 (r x : ℝ) : ℝ := -log ‖1 - (r : ℂ) * q9 x‖

lemma q42 (x : ℝ) : ‖q9 x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma q14 (r x : ℝ) :
    ‖1 - (r : ℂ) * q9 x‖ ^ 2 = (1 - r) ^ 2 + 4 * r * sin x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, q42]
  simp only [norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul,
    Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold q9
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero]
  rw [Real.cos_two_mul_eq_one_sub]
  ring

lemma q76 {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    q6 1 x = -log (2 * sin x) := by
  unfold q6
  have hp : 0 ≤ 2 * sin x := by linarith [q3 hx₀ hx₁]
  congr 2
  have h := q14 1 x
  have hh : ‖1 - ((1 : ℝ) : ℂ) * q9 x‖ ^ 2 = (2 * sin x) ^ 2 := by
    rw [h]
    ring
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).1 hh
  simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hp] using he

lemma q66 {r x : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1)
    (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    ‖q6 r x‖ ≤ log 2 - log (sin x) := by
  have hs := q3 hx₀ hx₁
  have hr : 0 ≤ r := by linarith
  have hlow : sin x ≤ ‖1 - (r : ℂ) * q9 x‖ := by
    have H := q14 r x
    have h₁ : 1 ≤ 4 * r := by linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (sin x))
    nlinarith [norm_nonneg (1 - (r : ℂ) * q9 x), sq_nonneg (1 - r)]
  have hu : ‖1 - (r : ℂ) * q9 x‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((r : ℂ) * q9 x)
    rw [norm_one, norm_mul, q42, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr] at h
    linarith
  have hp := hs.trans_le hlow
  have hlog := Real.log_le_log hs hlow
  have hlog' := Real.log_le_log hp hu
  have hneg : log (sin x) ≤ 0 := log_nonpos hs.le (sin_le_one _)
  have hpos : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, q6, abs_neg, abs_le]
  constructor <;> linarith

lemma q60 {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : ℝ) :
    HasSum (fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) * cos (q1 n * x))
      (q6 r x) := by
  let z := (r : ℂ) * q9 x
  have hn : ‖z‖ < 1 := by
    simpa [z, norm_mul, q42, Real.norm_eq_abs, abs_of_nonneg hr₀] using hr₁
  have h' : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      (-Complex.log (1 - z)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hn
  have hreal := Complex.reCLM.hasSum h'
  have hterm (n : ℕ) :
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re =
        r ^ (n + 1) / ((n : ℝ) + 1) * cos (q1 n * x) := by
    have hpow : q9 x ^ (n + 1) =
        Complex.exp ((↑(q1 n * x) : ℂ) * Complex.I) := by
      unfold q9
      rw [← Complex.exp_nat_mul]
      congr 1
      unfold q1
      push_cast
      ring
    have he : z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) =
        ((r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) *
          Complex.exp ((↑(q1 n * x) : ℂ) * Complex.I) := by
      rw [show z = (r : ℂ) * q9 x from rfl, mul_pow, hpow]
      push_cast
      ring
    rw [he, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, sub_self, add_zero]
  simpa only [Complex.reCLM_apply, hterm, Complex.neg_re, Complex.log_re, q6, z] using hreal

lemma q22 {x : ℝ} (hx : 0 ≤ x) (p : ℕ) : 0 ≤ mon p x :=
  div_nonneg (pow_nonneg hx _) (by positivity)

lemma q85 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    mon p x ≤ mon p y :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

lemma q25 (p : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) * q4 p n)
      (∫ x in 0..(Real.pi / 2), mon p x * q6 r x) := by
  let F (n : ℕ) (x : ℝ) := mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * cos (q1 n * x))
  have hC (n : ℕ) : Continuous (F n) := by
    unfold F
    exact (q7 _).mul (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
  have hB : Summable (fun n : ℕ => mon p (Real.pi / 2) * r ^ (n + 1)) :=
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr₀ hr₁))).mul_left _
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := (Real.pi / 2)) (μ := volume)
    (F := F) (f := fun x => mon p x * q6 r x)
    (fun n _ => mon p (Real.pi / 2) * r ^ (n + 1))
    (fun n => (hC n).aestronglyMeasurable) ?_ (.of_forall fun _ _ => hB)
    intervalIntegrable_const (.of_forall fun x _ => (q60 hr₀ hr₁ x).mul_left (mon p x))
  · have h (n : ℕ) :
        (∫ x in 0..(Real.pi / 2), F n x) = r ^ (n + 1) / ((n : ℝ) + 1) * q4 p n := by
      rw [q4, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      unfold F
      ring
    simpa only [h] using hsum
  · intro n
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    have hd : r ^ (n + 1) / ((n : ℝ) + 1) ≤ r ^ (n + 1) := by
      apply div_le_self (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdn : 0 ≤ r ^ (n + 1) / ((n : ℝ) + 1) := by positivity
    change ‖mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * cos (q1 n * x))‖ ≤ mon p (Real.pi / 2) * r ^ (n + 1)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (q22 hx.1.le _), Real.norm_of_nonneg hdn]
    calc
      mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * ‖cos (q1 n * x)‖) ≤
          mon p x * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (q22 hx.1.le _)
        exact mul_le_of_le_one_right hdn (by simpa [Real.norm_eq_abs] using abs_cos_le_one (q1 n * x))
      _ ≤ _ := mul_le_mul (q85 hx.1.le hx.2 _) hd hdn (q22 pi_div_two_pos.le _)

noncomputable def q15 (m : ℕ) : ℝ := 1 - ((m : ℝ) + 2)⁻¹

lemma q52 (m : ℕ) : 1 / 2 ≤ q15 m := by
  unfold q15
  have h : ((m : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith

lemma q29 (m : ℕ) : 0 ≤ q15 m := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (q52 m)

lemma q30 (m : ℕ) : q15 m < 1 := by
  have h : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
  unfold q15
  linarith

lemma q43 : Tendsto q15 atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  unfold q15
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

lemma q53 {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    Tendsto (fun m => q6 (q15 m) x) atTop (𝓝 (-log (2 * sin x))) := by
  have hc : Continuous (fun r : ℝ => ‖1 - (r : ℂ) * q9 x‖) := by fun_prop
  have hn : ‖1 - ((1 : ℝ) : ℂ) * q9 x‖ ≠ 0 := by
    intro hh
    have he := q14 1 x
    rw [hh] at he
    nlinarith [sq_pos_of_pos (q3 hx₀ hx₁)]
  have hlog : ContinuousAt log ‖1 - ((1 : ℝ) : ℂ) * q9 x‖ :=
    Real.continuousAt_log hn
  have hcomp : ContinuousAt (fun r => q6 r x) 1 :=
    (ContinuousAt.comp' (f := fun r : ℝ => ‖1 - (r : ℂ) * q9 x‖)
      hlog (hc.continuousAt (x := (1 : ℝ)))).neg
  rw [← q76 hx₀ hx₁]
  exact hcomp.tendsto.comp q43

lemma q23 : IntervalIntegrable (fun x : ℝ => log (sin x)) volume 0 (Real.pi / 2) :=
  intervalIntegrable_log_sin

lemma q19 (p : ℕ) :
    Tendsto (fun m => ∫ x in 0..(Real.pi / 2), mon p x * q6 (q15 m) x) atTop
      (𝓝 (∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x)))) := by
  have hbound : IntervalIntegrable (fun x => mon p (Real.pi / 2) * (log 2 - log (sin x))) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_const.sub q23).const_mul _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => mon p (Real.pi / 2) * (log 2 - log (sin x))) ?_ ?_ hbound ?_
  · apply Eventually.of_forall
    intro m
    have hm : Measurable (fun x => mon p x * q6 (q15 m) x) := by
      have hc : Continuous (fun x : ℝ => ‖1 - (q15 m : ℂ) * q9 x‖) := by
        unfold q9
        fun_prop
      exact (q7 _).measurable.mul (Real.measurable_log.comp hc.measurable).neg
    exact hm.aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    rw [norm_mul, Real.norm_of_nonneg (q22 hx.1.le _)]
    have hB := q66 (q52 m) (q30 m).le hx.1 hx.2
    exact mul_le_mul (q85 hx.1.le hx.2 _) hB (norm_nonneg _) (q22 pi_div_two_pos.le _)
  · apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    exact (q53 hx.1 hx.2).const_mul _

lemma q87 (k : ℕ) :
    (∫ x in 0..(Real.pi / 2), mon (2 * k + 1) x * (-log (2 * sin x))) = q11 k 0 := by
  have hsum m := (q25 (2 * k + 1) (q29 m) (q30 m)).tsum_eq
  have he (m n : ℕ) : q15 m ^ (n + 1) / ((n : ℝ) + 1) * q4 (2 * k + 1) n =
      q15 m ^ (n + 1) * q32 k 0 n := by
    unfold q32 q18
    ring
  simp_rw [he] at hsum
  have ht := tendsto_tsum_of_dominated_convergence (q41 k 0).norm
      (f := fun m n => q15 m ^ (n + 1) * q32 k 0 n)
      (g := q32 k 0) (fun n => by simpa using (q43.pow (n + 1)).mul_const (q32 k 0 n))
      (Eventually.of_forall fun m n => by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (q29 m) _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (q29 m) (q30 m).le))
  exact tendsto_nhds_unique (q19 (2 * k + 1))
    (ht.congr (fun m => hsum m))

/-! Integration by parts transfers the cotangent q2 to the logarithm integral. -/

lemma q54 :
    Tendsto (fun x : ℝ => x * log (sin x)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => sin x * log (sin x)) :=
    Real.continuous_mul_log.comp continuous_sin
  have h := (hc.continuousAt (x := 0)).tendsto
  have ht : Tendsto (fun x : ℝ => -(Real.pi / 2) * (sin x * log (sin x))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sin_zero, zero_mul, mul_zero] using
      (h.mono_left nhdsWithin_le_nhds).const_mul (-(Real.pi / 2))
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ ht
  have hx₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hx₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < (Real.pi / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds pi_div_two_pos)
  filter_upwards [hx₀, hx₁] with x h₀ h₁
  have hs := q3 h₀ h₁.le
  have hl : log (sin x) ≤ 0 := log_nonpos hs.le (sin_le_one _)
  have hxs : x ≤ (Real.pi / 2) * sin x := calc
    x = (Real.pi / 2) * (2 / π * x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin h₀.le h₁.le) pi_div_two_pos.le
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀.le hl)]
  have hh := mul_le_mul_of_nonneg_right hxs (neg_nonneg.mpr hl)
  linarith only [show -(x * log (sin x)) = x * (-log (sin x)) by ring,
    show -(Real.pi / 2) * (sin x * log (sin x)) = ((Real.pi / 2) * sin x) * (-log (sin x)) by ring, hh]

lemma q45 (p : ℕ) :
    Tendsto (fun x : ℝ => mon (p + 1) x * log (sin x)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x ^ p / ((p + 1).factorial : ℝ)) := by fun_prop
  have h := ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).mul q54
  have he (x : ℝ) :
      x ^ p / ↑(p + 1).factorial * (x * log (sin x)) =
      mon (p + 1) x * log (sin x) := by
    rw [mon, pow_succ]
    ring
  simpa only [he, mul_zero] using h

lemma q77 (k : ℕ) :
    cotMoment (k + 1) =
      mon (2 * (k + 1)) (Real.pi / 2) * log 2 +
      ∫ x in 0..(Real.pi / 2), mon (2 * k + 1) x * (-log (2 * sin x)) := by
  let p := 2 * k + 1
  have hp : p + 1 = 2 * (k + 1) := by dsimp [p]; omega
  have hlog : IntervalIntegrable (fun x => mon p x * log (sin x)) volume 0 (Real.pi / 2) :=
    q23.continuousOn_mul (q7 _).continuousOn
  have hcot := q68 (p := p + 1) (by omega)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
      HasDerivAt (fun x => mon (p + 1) x * log (sin x))
        (mon p x * log (sin x) + mon (p + 1) x * (cos x / sin x)) x := by
    have hl := (Real.hasDerivAt_log (q3 hx.1 hx.2.le).ne').comp x (hasDerivAt_sin x)
    have hh : (sin x)⁻¹ * cos x = cos x / sin x := by ring
    rw [hh] at hl
    exact (q20 p x).fun_mul hl
  have hright : Tendsto (fun x => mon (p + 1) x * log (sin x)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hc := (Real.continuousAt_log (x := sin (Real.pi / 2)) (by simp)).comp
      (continuous_sin.continuousAt (x := (Real.pi / 2)))
    have htt : ContinuousAt (fun x => mon (p + 1) x * log (sin x)) (Real.pi / 2) :=
      ((q7 (p + 1)).continuousAt (x := (Real.pi / 2))).mul hc
    simpa only [sin_pi_div_two, log_one, mul_zero] using
      htt.tendsto.mono_left nhdsWithin_le_nhds
  have he := integral_eq_sub_of_hasDerivAt_of_tendsto pi_div_two_pos hd
    (hlog.add hcot) (q45 p) hright
  rw [intervalIntegral.integral_add hlog hcot, sub_self] at he
  have hmon : (∫ x in 0..(Real.pi / 2), mon p x) = mon (p + 1) (Real.pi / 2) := by
    simpa only [q35 (Nat.succ_ne_zero p), sub_zero] using
      integral_eq_sub_of_hasDerivAt (a := 0) (b := (Real.pi / 2)) (fun x _ => q20 p x)
        ((q7 p).intervalIntegrable _ _)
  have hh :
      (∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x))) =
        -log 2 * mon (p + 1) (Real.pi / 2) - ∫ x in 0..(Real.pi / 2), mon p x * log (sin x) := by
    rw [← hmon, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((q7 p).const_mul (-log 2) |>.intervalIntegrable _ _) hlog]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (q3 hx.1 hx.2).ne']
    ring
  rw [cotMoment, ← hp]
  change _ = mon (p + 1) (Real.pi / 2) * log 2 + ∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x))
  rw [hh]
  linarith only [he, show mon (p + 1) (Real.pi / 2) * log 2 + (-log 2) * mon (p + 1) (Real.pi / 2) = 0 by ring]

lemma q49 (k : ℕ) :
    cotMoment (k + 1) =
      (∑ j ∈ range (k + 1), (-(1 / 4) : ℝ) ^ j *
        mon (2 * (k + 1 - j)) (Real.pi / 2) * eta j) +
      (-(1 / 4) : ℝ) ^ (k + 1) * (eta (k + 1) + zetaOdd (k + 1)) := by
  rw [q77, q87, q44, Finset.sum_range_succ _ k]
  rw [Finset.sum_range_succ' (fun j : ℕ =>
    (-(1 / 4) : ℝ) ^ j * mon (2 * (k + 1 - j)) (Real.pi / 2) * eta j) k]
  have hη : eta 0 = log 2 := by simp [eta]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_zero, q34, mul_one, pow_zero, one_mul,
    Nat.zero_add, hη]
  have hs (j : ℕ) : k + 1 - (j + 1) = k - j := by omega
  simp only [hs]
  ring

lemma q74 {N j : ℕ} (hj : j ≤ N) :
    (-(1 / 4) : ℝ) ^ j * mon (2 * (N - j)) (Real.pi / 2) =
      (1 / (2 : ℝ) ^ (2 * N)) *
        ((-1 : ℝ) ^ j * π ^ (2 * N - 2 * j) / ((2 * N - 2 * j).factorial : ℝ)) := by
  have hm : 2 * (N - j) = 2 * N - 2 * j := by omega
  have hN : 2 * N = 2 * j + 2 * (N - j) := by omega
  have hh : (-(1 / 4) : ℝ) ^ j = (-1 : ℝ) ^ j / (2 : ℝ) ^ (2 * j) := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← div_pow]
    norm_num
  have hpow : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * (N - j)) := by
    rw [← pow_add, ← hN]
  rw [hh, mon, div_pow, ← hm, hpow]
  ring

lemma q82 {N : ℕ} (hN : 0 < N) :
    eta N + zetaOdd N = 2 * (1 - 1 / (2 : ℝ) ^ (2 * N + 1)) * zetaOdd N := by
  rw [eta, if_neg hN.ne', pow_succ (2 : ℝ)]
  ring

lemma cotMoment_closed (k : ℕ) : cotMoment (k + 1) = closedForm (k + 1) := by
  rw [q49, closedForm, mul_add (1 / (2 : ℝ) ^ (2 * (k + 1))), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [q74 (Finset.mem_range.mp hj).le]
    ring
  · rw [q82 (by omega)]
    have h : (-(1 / 4) : ℝ) ^ (k + 1) =
        (1 / (2 : ℝ) ^ (2 * (k + 1))) * (-1 : ℝ) ^ (k + 1) := by
      simpa [q34] using (q74 (N := k + 1) (j := k + 1) le_rfl)
    rw [h]
    ring

end Proof_S_arxiv_2111_07097

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07097.main := by
  intro N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simpa only [Proof_S_arxiv_2111_07097.cotMoment_closed] using
    Proof_S_arxiv_2111_07097.tendsto_partial_cot (Nat.succ_pos k)
