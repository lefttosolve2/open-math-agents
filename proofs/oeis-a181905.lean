import OMAStatements.S_oeis_a181905

namespace OMA.P_oeis_a181905

open scoped BigOperators Topology
open Complex Filter Set PowerSeries OMA.S_oeis_a181905

/-! ### Part 1: Basic `log`, `exp`, and `qPoch` product lemmas -/

private lemma norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 2) :
    ‖Complex.log (1 - w)‖ ≤ 2 * ‖w‖ := by
  have hlt : ‖-w‖ < 1 := by simpa using lt_of_le_of_lt hw (by norm_num)
  have h1 := Complex.norm_log_one_add_le (z := -w) hlt
  have h2 : 1 + -w = 1 - w := by ring
  rw [h2, norm_neg] at h1
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ * (1 / 2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg w)
  have hm1 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ * (1 / 2) * 2 :=
    mul_le_mul hsq hinv (inv_nonneg.mpr hpos.le) (by positivity)
  nlinarith [norm_nonneg w]

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have : w = 1 := by linear_combination -h
  rw [this, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  left
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [sub_re, one_re]
  linarith

private lemma exp_log_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (Complex.log (1 - w)) = 1 - w :=
  Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hw)

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private lemma tendsto_prod_range_of_tail_bound {a : ℕ → ℂ} (M : ℕ)
    (hbound : ∀ n, M ≤ n → ‖a n - 1‖ ≤ (1 : ℝ) / 2)
    (hsum : Summable (fun n => ‖a n - 1‖)) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, a n) atTop
      (𝓝 ((∏ n ∈ Finset.range M, a n) *
        Complex.exp (∑' n : ℕ, Complex.log (a (n + M))))) := by
  have hlog_bound : ∀ n : ℕ, ‖Complex.log (a (n + M))‖ ≤ 2 * ‖a (n + M) - 1‖ := by
    intro n
    have hb : ‖1 - a (n + M)‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]; exact hbound (n + M) (Nat.le_add_left M n)
    have h := norm_log_one_sub_le hb
    rwa [show 1 - (1 - a (n + M)) = a (n + M) by ring, norm_sub_rev] at h
  have hsum_shift : Summable (fun n => 2 * ‖a (n + M) - 1‖) :=
    ((summable_nat_add_iff M).mpr hsum).mul_left 2
  have hsum_log : Summable (fun n => Complex.log (a (n + M))) :=
    Summable.of_norm_bounded hsum_shift hlog_bound
  have hexp_lim : Tendsto (fun K => Complex.exp (∑ n ∈ Finset.range K, Complex.log (a (n + M))))
      atTop (𝓝 (Complex.exp (∑' n : ℕ, Complex.log (a (n + M))))) :=
    (Complex.continuous_exp.tendsto _).comp hsum_log.hasSum.tendsto_sum_nat
  have hprod_lim : Tendsto (fun K => (∏ n ∈ Finset.range M, a n) *
      Complex.exp (∑ n ∈ Finset.range K, Complex.log (a (n + M)))) atTop
      (𝓝 ((∏ n ∈ Finset.range M, a n) *
        Complex.exp (∑' n : ℕ, Complex.log (a (n + M))))) :=
    tendsto_const_nhds.mul hexp_lim
  rw [← tendsto_add_atTop_iff_nat M]
  refine hprod_lim.congr fun K => ?_
  rw [add_comm K M, Finset.prod_range_add]
  congr 1
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun n _ => ?_
  have hb : ‖1 - a (n + M)‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (hbound (n + M) (Nat.le_add_left M n)) (by norm_num)
  have h := exp_log_one_sub hb
  simpa [sub_sub_cancel, add_comm] using h

private noncomputable def qPoch (r : ℝ) (w : ℂ) : ℂ :=
  limUnder atTop (fun N => ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1) * w))

private lemma norm_ofReal_pow_mul {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) (w : ℂ) :
    ‖(r : ℂ) ^ n * w‖ = r ^ n * ‖w‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

private lemma qPoch_eq_tail_exp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ} (M : ℕ)
    (hM : ∀ n, M ≤ n → r ^ (n + 1) * ‖w‖ ≤ 1 / 2) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1) * w)) atTop
      (𝓝 ((∏ n ∈ Finset.range M, (1 - (r : ℂ) ^ (n + 1) * w)) *
        Complex.exp (∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)))) := by
  have hbound : ∀ n, M ≤ n → ‖(1 - (r : ℂ) ^ (n + 1) * w) - 1‖ ≤ 1 / 2 := by
    intro n hn
    rw [sub_sub_cancel_left, norm_neg, norm_ofReal_pow_mul hr0.le]
    exact hM n hn
  have hsum : Summable (fun n : ℕ => ‖(1 - (r : ℂ) ^ (n + 1) * w) - 1‖) := by
    have hg : Summable (fun n : ℕ => r ^ (n + 1) * ‖w‖) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (r * ‖w‖)).congr fun n => by rw [pow_succ']; ring
    exact hg.congr fun n => by rw [sub_sub_cancel_left, norm_neg, norm_ofReal_pow_mul hr0.le]
  exact tendsto_prod_range_of_tail_bound M hbound hsum

private lemma qPoch_has_limit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (w : ℂ) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1) * w)) atTop (𝓝 (qPoch r w)) := by
  have hpow : Tendsto (fun n : ℕ => r ^ (n + 1) * ‖w‖) atTop (𝓝 (0 * ‖w‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  rw [zero_mul] at hpow
  rcases (Metric.tendsto_atTop.mp hpow) ((1 : ℝ) / 2) (by norm_num) with ⟨M, hM⟩
  have hM' : ∀ n, M ≤ n → r ^ (n + 1) * ‖w‖ ≤ 1 / 2 := by
    intro n hn
    have := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (norm_nonneg w))] at this
    exact this.le
  have ht := qPoch_eq_tail_exp hr0 hr1 M hM'
  have heq : qPoch r w = _ := ht.limUnder_eq
  rwa [heq]

private lemma qPoch_eq_tail {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ} (M : ℕ)
    (hM : ∀ n, M ≤ n → r ^ (n + 1) * ‖w‖ ≤ 1 / 2) :
    qPoch r w = (∏ n ∈ Finset.range M, (1 - (r : ℂ) ^ (n + 1) * w)) *
      Complex.exp (∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)) :=
  (qPoch_eq_tail_exp hr0 hr1 M hM).limUnder_eq

private lemma qPoch_differentiable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Differentiable ℂ (qPoch r) := by
  intro w0
  let R : ℝ := ‖w0‖ + 1
  have hRpos : 0 < R := by positivity
  have hpow : Tendsto (fun n : ℕ => r ^ (n + 1) * R) atTop (𝓝 (0 * R)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)).mul_const R
  rw [zero_mul] at hpow
  rcases (Metric.tendsto_atTop.mp hpow) ((1 : ℝ) / 2) (by norm_num) with ⟨M, hM⟩
  have hMR : ∀ n, M ≤ n → r ^ (n + 1) * R ≤ 1 / 2 := by
    intro n hn
    have := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) hRpos.le)] at this
    exact this.le
  let U : Set ℂ := Metric.ball 0 R
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hw0U : w0 ∈ U := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hle : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)‖ ≤ 2 * (r ^ (n + M + 1) * R) := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hb1 : r ^ (n + M + 1) * ‖w‖ ≤ r ^ (n + M + 1) * R :=
      mul_le_mul_of_nonneg_left hw.le (pow_nonneg hr0.le _)
    have hb2 : r ^ (n + M + 1) * R ≤ 1 / 2 := hMR (n + M) (Nat.le_add_left M n)
    have hnw : ‖(r : ℂ) ^ (n + M + 1) * w‖ ≤ 1 / 2 := by
      rw [norm_ofReal_pow_mul hr0.le]; linarith
    calc ‖Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)‖
        ≤ 2 * ‖(r : ℂ) ^ (n + M + 1) * w‖ := norm_log_one_sub_le hnw
      _ = 2 * (r ^ (n + M + 1) * ‖w‖) := by rw [norm_ofReal_pow_mul hr0.le]
      _ ≤ 2 * (r ^ (n + M + 1) * R) := by linarith
  have hsumU : Summable (fun n : ℕ => 2 * (r ^ (n + M + 1) * R)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left (2 * r ^ (M + 1) * R)).congr fun n => by
      rw [show n + M + 1 = (M + 1) + n by omega, pow_add]; ring
  have hdiff_term : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)) U := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hb : ‖(r : ℂ) ^ (n + M + 1) * w‖ < 1 := by
      rw [norm_ofReal_pow_mul hr0.le]
      have h1 : r ^ (n + M + 1) * ‖w‖ ≤ r ^ (n + M + 1) * R :=
        mul_le_mul_of_nonneg_left hw.le (pow_nonneg hr0.le _)
      have h2 := hMR (n + M) (Nat.le_add_left M n)
      linarith
    have hlin : DifferentiableAt ℂ (fun z : ℂ => 1 - (r : ℂ) ^ (n + M + 1) * z) w :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    exact (hlin.clog (one_sub_mem_slitPlane hb)).differentiableWithinAt
  have hdiff_sum : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w)) U :=
    differentiableOn_tsum_of_summable_norm hsumU hdiff_term hUopen hle
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w : ℂ => (∏ n ∈ Finset.range M, (1 - (r : ℂ) ^ (n + 1) * w)) *
        Complex.exp (∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w))) U := by
    refine DifferentiableOn.mul ?_ hdiff_sum.cexp
    refine DifferentiableOn.fun_finset_prod fun n _ => ?_
    exact (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
  have heqOn : EqOn (qPoch r)
      (fun w : ℂ => (∏ n ∈ Finset.range M, (1 - (r : ℂ) ^ (n + 1) * w)) *
        Complex.exp (∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + M + 1) * w))) U := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    apply qPoch_eq_tail hr0 hr1 M
    intro n hn
    exact le_trans (mul_le_mul_of_nonneg_left hw.le (pow_nonneg hr0.le _)) (hMR n hn)
  exact (hdiff_rhs.congr heqOn).differentiableAt (hUopen.mem_nhds hw0U)

private lemma qPoch_eq_zero_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (w : ℂ) :
    qPoch r w = 0 ↔ ∃ n : ℕ, (r : ℂ) ^ (n + 1) * w = 1 := by
  have hpow : Tendsto (fun n : ℕ => r ^ (n + 1) * ‖w‖) atTop (𝓝 (0 * ‖w‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)).mul_const ‖w‖
  rw [zero_mul] at hpow
  rcases (Metric.tendsto_atTop.mp hpow) ((1 : ℝ) / 2) (by norm_num) with ⟨M, hM⟩
  have hM' : ∀ n, M ≤ n → r ^ (n + 1) * ‖w‖ ≤ 1 / 2 := by
    intro n hn
    have := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (norm_nonneg w))] at this
    exact this.le
  rw [qPoch_eq_tail hr0 hr1 M hM']
  simp only [mul_eq_zero, Complex.exp_ne_zero, or_false, Finset.prod_eq_zero_iff, Finset.mem_range,
    sub_eq_zero]
  constructor
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn.symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, hn.symm⟩
    by_contra hge
    have hle := hM' n (not_lt.mp hge)
    have hnorm : ‖(r : ℂ) ^ (n + 1) * w‖ = 1 := by rw [hn, norm_one]
    rw [norm_ofReal_pow_mul hr0.le] at hnorm
    linarith

private lemma qPoch_mul_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (w : ℂ) :
    (1 - (r : ℂ) * w) * qPoch r ((r : ℂ) * w) = qPoch r w := by
  have h1 := (tendsto_const_nhds (x := 1 - (r : ℂ) * w)).mul (qPoch_has_limit hr0 hr1 ((r : ℂ) * w))
  have h2 := (qPoch_has_limit hr0 hr1 w).comp (tendsto_add_atTop_nat 1)
  have heq : (fun N => (1 - (r : ℂ) * w) *
      ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1) * ((r : ℂ) * w))) =
      (fun N => ∏ n ∈ Finset.range (N + 1), (1 - (r : ℂ) ^ (n + 1) * w)) := by
    ext N
    rw [Finset.prod_range_succ']
    simp only [zero_add, pow_one]
    rw [mul_comm (1 - (r : ℂ) * w)]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma qPoch_one_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : qPoch r 1 ≠ 0 := by
  rw [ne_eq, qPoch_eq_zero_iff hr0 hr1 1]
  rintro ⟨n, hn⟩
  have hnorm : ‖(r : ℂ) ^ (n + 1) * 1‖ = 1 := by rw [hn, norm_one]
  rw [mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hnorm
  have hlt : r ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)
  linarith

/-! ### Part 2: `thetaP`, `Pfun`, and `Efun` on `ℂ` -/

private noncomputable def thetaP (r : ℝ) (z : ℂ) : ℂ :=
  (1 - z) * qPoch r z * qPoch r z⁻¹

private lemma thetaP_mul_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ≠ 0) :
    thetaP r ((r : ℂ) * z) = -z⁻¹ * thetaP r z := by
  unfold thetaP
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have h1 := qPoch_mul_r hr0 hr1 z
  have h2 := qPoch_mul_r hr0 hr1 ((r : ℂ) * z)⁻¹
  have h3 : (r : ℂ) * ((r : ℂ) * z)⁻¹ = z⁻¹ := by field_simp [hrne, hz]
  rw [h3] at h2
  calc (1 - (r : ℂ) * z) * qPoch r ((r : ℂ) * z) * qPoch r ((r : ℂ) * z)⁻¹
      = qPoch r z * ((1 - z⁻¹) * qPoch r z⁻¹) := by rw [h1, ← h2]
    _ = -z⁻¹ * ((1 - z) * qPoch r z * qPoch r z⁻¹) := by
        have hinv : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by field_simp [hz]; ring
        rw [hinv]; ring

private lemma thetaP_eq_zero_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ≠ 0) :
    thetaP r z = 0 ↔ ∃ m : ℤ, z = (r : ℂ) ^ m := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  unfold thetaP
  simp only [mul_eq_zero, sub_eq_zero, qPoch_eq_zero_iff hr0 hr1]
  constructor
  · rintro ((h1 | ⟨n, hn⟩) | ⟨n, hn⟩)
    · exact ⟨0, by rw [← h1, zpow_zero]⟩
    · refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      have : (r : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hrne
      field_simp [this]
      linear_combination hn
    · refine ⟨((n + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast]
      have := congrArg (· * z) hn
      simp only [one_mul] at this
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one] at this
      exact this.symm
  · rintro ⟨m, rfl⟩
    cases m with
    | ofNat k =>
      cases k with
      | zero => left; left; simp
      | succ n =>
        right
        refine ⟨n, ?_⟩
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact mul_inv_cancel₀ (pow_ne_zero _ hrne)
    | negSucc n =>
      left; right
      refine ⟨n, ?_⟩
      rw [zpow_negSucc]
      exact mul_inv_cancel₀ (pow_ne_zero _ hrne)

private noncomputable def phi (w : ℂ) : ℂ := w * (1 + w) / (1 - w) ^ 3

private lemma phi_inv {w : ℂ} (hw : w ≠ 0) : phi w⁻¹ = -phi w := by
  unfold phi
  by_cases h1w : 1 - w = 0
  · have : w = 1 := by linear_combination -h1w
    subst this; simp
  · have h1 : 1 - w⁻¹ = -(1 - w) / w := by field_simp [hw]; ring
    have h2 : 1 + w⁻¹ = (1 + w) / w := by field_simp [hw]; ring
    rw [h1, h2]
    field_simp [hw, h1w]

private lemma norm_phi_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖phi w‖ ≤ 12 * ‖w‖ := by
  unfold phi
  rw [norm_div, norm_mul, norm_pow]
  have h1w : (1 : ℝ) / 2 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  have hden : (1 : ℝ) / 8 ≤ ‖1 - w‖ ^ 3 := by
    calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
      _ ≤ ‖1 - w‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h1w 3
  have hnum : ‖1 + w‖ ≤ 3 / 2 := by
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ = 1 + ‖w‖ := by rw [norm_one]
      _ ≤ 3 / 2 := by linarith
  have hmul : ‖w‖ * ‖1 + w‖ ≤ ‖w‖ * (3 / 2) :=
    mul_le_mul_of_nonneg_left hnum (norm_nonneg w)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

private noncomputable def Pfun (r : ℝ) (v : ℂ) : ℂ :=
  Complex.exp v * (qPoch r 1) ^ 6 * thetaP r (Complex.exp (2 * v)) /
    (thetaP r (Complex.exp v)) ^ 4

private noncomputable def Efun (r : ℝ) (v : ℂ) : ℂ :=
  phi (Complex.exp v) +
    ∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
      phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v)))

private lemma Pfun_add_two_pi_I (r : ℝ) (v : ℂ) :
    Pfun r (v + 2 * Real.pi * Complex.I) = Pfun r v := by
  unfold Pfun
  have h1 : Complex.exp (v + 2 * Real.pi * Complex.I) = Complex.exp v := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (2 * (v + 2 * Real.pi * Complex.I)) = Complex.exp (2 * v) := by
    rw [show 2 * (v + 2 * Real.pi * Complex.I) = 2 * v + (2 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2]

private lemma Pfun_add_log_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) :
    Pfun r (v + (Real.log r : ℂ)) = Pfun r v := by
  unfold Pfun
  have hlr : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr0]
  have h1 : Complex.exp (v + (Real.log r : ℂ)) = (r : ℂ) * Complex.exp v := by
    rw [Complex.exp_add, hlr, mul_comm]
  have h2 : Complex.exp (2 * (v + (Real.log r : ℂ))) = (r : ℂ) * ((r : ℂ) * Complex.exp (2 * v)) := by
    rw [show 2 * (v + (Real.log r : ℂ)) = 2 * v + (Real.log r : ℂ) + (Real.log r : ℂ) by ring]
    rw [Complex.exp_add, Complex.exp_add, hlr]; ring
  have hz : Complex.exp v ≠ 0 := Complex.exp_ne_zero v
  have hz2 : Complex.exp (2 * v) ≠ 0 := Complex.exp_ne_zero (2 * v)
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [h1, h2, thetaP_mul_r hr0 hr1 hz, thetaP_mul_r hr0 hr1 (mul_ne_zero hrne hz2),
    thetaP_mul_r hr0 hr1 hz2]
  have hexp2 : Complex.exp (2 * v) = Complex.exp v ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  rw [hexp2]
  by_cases ht : thetaP r (Complex.exp v) = 0
  · simp [ht]
  · field_simp [hz, hrne, ht]

private lemma Efun_summable_of_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (R : ℝ) :
    ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℕ) (v : ℂ), ‖v‖ ≤ R →
        ‖(r : ℂ) ^ (k + M + 1) * Complex.exp v‖ ≤ 1 / 2 ∧
        ‖(r : ℂ) ^ (k + M + 1) * Complex.exp (-v)‖ ≤ 1 / 2 ∧
        ‖phi ((r : ℂ) ^ (k + M + 1) * Complex.exp v) -
          phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-v))‖ ≤ C * r ^ (k + M + 1) := by
  let B : ℝ := Real.exp R
  have hBpos : 0 < B := Real.exp_pos R
  have hpow : Tendsto (fun n : ℕ => r ^ (n + 1) * B) atTop (𝓝 (0 * B)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)).mul_const B
  rw [zero_mul] at hpow
  rcases (Metric.tendsto_atTop.mp hpow) ((1 : ℝ) / 2) (by norm_num) with ⟨M, hM⟩
  refine ⟨M, 24 * B, by positivity, fun k v hv => ?_⟩
  have hre : |v.re| ≤ R := le_trans (Complex.abs_re_le_norm v) hv
  have he1 : ‖Complex.exp v‖ ≤ B := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hre)
  have he2 : ‖Complex.exp (-v)‖ ≤ B := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) hre)
  have hMB : r ^ (k + M + 1) * B ≤ 1 / 2 := by
    have := hM (k + M) (Nat.le_add_left M k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) hBpos.le)] at this
    exact this.le
  have h1 : ‖(r : ℂ) ^ (k + M + 1) * Complex.exp v‖ ≤ 1 / 2 := by
    rw [norm_ofReal_pow_mul hr0.le]
    exact le_trans (mul_le_mul_of_nonneg_left he1 (pow_nonneg hr0.le _)) hMB
  have h2 : ‖(r : ℂ) ^ (k + M + 1) * Complex.exp (-v)‖ ≤ 1 / 2 := by
    rw [norm_ofReal_pow_mul hr0.le]
    exact le_trans (mul_le_mul_of_nonneg_left he2 (pow_nonneg hr0.le _)) hMB
  refine ⟨h1, h2, ?_⟩
  calc ‖phi ((r : ℂ) ^ (k + M + 1) * Complex.exp v) -
          phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-v))‖
      ≤ ‖phi ((r : ℂ) ^ (k + M + 1) * Complex.exp v)‖ +
          ‖phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-v))‖ := norm_sub_le _ _
    _ ≤ 12 * ‖(r : ℂ) ^ (k + M + 1) * Complex.exp v‖ +
          12 * ‖(r : ℂ) ^ (k + M + 1) * Complex.exp (-v)‖ :=
        add_le_add (norm_phi_le h1) (norm_phi_le h2)
    _ ≤ 12 * (r ^ (k + M + 1) * B) + 12 * (r ^ (k + M + 1) * B) := by
        rw [norm_ofReal_pow_mul hr0.le, norm_ofReal_pow_mul hr0.le]
        have hm1 := mul_le_mul_of_nonneg_left he1 (pow_nonneg hr0.le (k + M + 1))
        have hm2 := mul_le_mul_of_nonneg_left he2 (pow_nonneg hr0.le (k + M + 1))
        linarith
    _ = 24 * B * r ^ (k + M + 1) := by ring

private lemma Efun_summable {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) :
    Summable (fun k : ℕ => phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
      phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v))) := by
  rcases Efun_summable_of_ball hr0 hr1 ‖v‖ with ⟨M, C, _, hM⟩
  rw [← summable_nat_add_iff M]
  have hs : Summable (fun k : ℕ => C * r ^ (k + M + 1)) :=
    ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * r ^ (M + 1))).congr fun k => by
      rw [show k + M + 1 = (M + 1) + k by omega, pow_add]; ring
  exact Summable.of_norm_bounded hs fun k => (hM k v le_rfl).2.2

private lemma Efun_add_two_pi_I (r : ℝ) (v : ℂ) :
    Efun r (v + 2 * Real.pi * Complex.I) = Efun r v := by
  unfold Efun
  have h1 : Complex.exp (v + 2 * Real.pi * Complex.I) = Complex.exp v := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (-(v + 2 * Real.pi * Complex.I)) = Complex.exp (-v) := by
    rw [show -(v + 2 * Real.pi * Complex.I) = -v + (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [h1, h2]

private lemma Efun_add_log_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) :
    Efun r (v + (Real.log r : ℂ)) = Efun r v := by
  have hlr : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr0]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have h1 : Complex.exp (v + (Real.log r : ℂ)) = (r : ℂ) * Complex.exp v := by
    rw [Complex.exp_add, hlr, mul_comm]
  have h2 : Complex.exp (-(v + (Real.log r : ℂ))) = (r : ℂ)⁻¹ * Complex.exp (-v) := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, hlr, mul_comm]
  have hs1 : Summable (fun k : ℕ => phi ((r : ℂ) ^ (k + 1) * Complex.exp v)) := by
    rcases Efun_summable_of_ball hr0 hr1 ‖v‖ with ⟨M, _, _, hM⟩
    rw [← summable_nat_add_iff M]
    have hgeom : Summable (fun k : ℕ => 12 * (r ^ (k + M + 1) * ‖Complex.exp v‖)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (12 * r ^ (M + 1) * ‖Complex.exp v‖)).congr fun k => by
        rw [show k + M + 1 = (M + 1) + k by omega, pow_add]; ring
    exact Summable.of_norm_bounded hgeom fun k => by
      have := norm_phi_le (hM k v le_rfl).1
      rwa [norm_ofReal_pow_mul hr0.le] at this
  have hs2 : Summable (fun k : ℕ => phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v))) := by
    have hsub := Efun_summable hr0 hr1 v
    simpa using hs1.sub hsub
  have hs1' : Summable (fun k : ℕ => phi ((r : ℂ) ^ (k + 1) * ((r : ℂ) * Complex.exp v))) := by
    have := (summable_nat_add_iff 1).mpr hs1
    exact this.congr fun k => by congr 1; ring
  have hs2' : Summable (fun k : ℕ => phi ((r : ℂ) ^ (k + 1) * ((r : ℂ)⁻¹ * Complex.exp (-v)))) := by
    have hsub := Efun_summable hr0 hr1 (v + (Real.log r : ℂ))
    rw [h1, h2] at hsub
    simpa using hs1'.sub hsub
  unfold Efun
  rw [h1, h2, hs1'.tsum_sub hs2', hs1.tsum_sub hs2]
  have hshift1 : (∑' k : ℕ, phi ((r : ℂ) ^ (k + 1) * ((r : ℂ) * Complex.exp v))) =
      (∑' k : ℕ, phi ((r : ℂ) ^ (k + 1) * Complex.exp v)) - phi ((r : ℂ) * Complex.exp v) := by
    rw [hs1.tsum_eq_zero_add]
    simp only [zero_add, pow_one, add_sub_cancel_left]
    refine tsum_congr fun k => by congr 1; ring
  have hshift2 : (∑' k : ℕ, phi ((r : ℂ) ^ (k + 1) * ((r : ℂ)⁻¹ * Complex.exp (-v)))) =
      phi (Complex.exp (-v)) + ∑' k : ℕ, phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v)) := by
    rw [hs2'.tsum_eq_zero_add]
    congr 1
    · congr 1; simp only [zero_add, pow_one]; field_simp [hrne]
    · refine tsum_congr fun k => by congr 1; field_simp [hrne]; ring
  have hphi_neg : phi (Complex.exp (-v)) = -phi (Complex.exp v) := by
    rw [Complex.exp_neg]
    exact phi_inv (Complex.exp_ne_zero v)
  rw [hshift1, hshift2, hphi_neg]
  ring

private lemma Pfun_differentiableAt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {v : ℂ}
    (hv : ∀ m : ℤ, Complex.exp v ≠ (r : ℂ) ^ m) :
    DifferentiableAt ℂ (Pfun r) v := by
  have hne : thetaP r (Complex.exp v) ≠ 0 := by
    rw [ne_eq, thetaP_eq_zero_iff hr0 hr1 (Complex.exp_ne_zero v)]
    push_neg; exact hv
  have htheta_diff : ∀ c : ℂ, DifferentiableAt ℂ (fun u => thetaP r (Complex.exp (c * u))) v := by
    intro c
    unfold thetaP
    have hexp : DifferentiableAt ℂ (fun u => Complex.exp (c * u)) v :=
      ((differentiableAt_const c).mul differentiableAt_id).cexp
    have hinv : DifferentiableAt ℂ (fun u => (Complex.exp (c * u))⁻¹) v :=
      hexp.inv (Complex.exp_ne_zero _)
    exact (((differentiableAt_const 1).sub hexp).mul
      ((qPoch_differentiable hr0 hr1 _).comp v hexp)).mul
      ((qPoch_differentiable hr0 hr1 _).comp v hinv)
  unfold Pfun
  have hnum : DifferentiableAt ℂ
      (fun u => Complex.exp u * (qPoch r 1) ^ 6 * thetaP r (Complex.exp (2 * u))) v :=
    (Complex.differentiableAt_exp.mul (differentiableAt_const _)).mul (htheta_diff 2)
  have hden : DifferentiableAt ℂ (fun u => (thetaP r (Complex.exp u)) ^ 4) v := by
    have h1 := htheta_diff 1
    simp only [one_mul] at h1
    exact h1.pow 4
  exact hnum.div hden (pow_ne_zero 4 hne)

private lemma Efun_differentiableAt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {v : ℂ}
    (hv : ∀ m : ℤ, Complex.exp v ≠ (r : ℂ) ^ m) :
    DifferentiableAt ℂ (Efun r) v := by
  rcases Efun_summable_of_ball hr0 hr1 (‖v‖ + 1) with ⟨M, C, _, hM⟩
  let U : Set ℂ := Metric.ball 0 (‖v‖ + 1)
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hvU : v ∈ U := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have htail_diff : DifferentiableOn ℂ
      (fun u => ∑' k : ℕ, (phi ((r : ℂ) ^ (k + M + 1) * Complex.exp u) -
        phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-u)))) U := by
    have hsumU : Summable (fun k : ℕ => C * r ^ (k + M + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * r ^ (M + 1))).congr fun k => by
        rw [show k + M + 1 = (M + 1) + k by omega, pow_add]; ring
    refine differentiableOn_tsum_of_summable_norm hsumU (fun k u hu => ?_) hUopen (fun k u hu => ?_)
    · rw [Metric.mem_ball, dist_zero_right] at hu
      have hb := hM k u hu.le
      have hne1 : 1 - (r : ℂ) ^ (k + M + 1) * Complex.exp u ≠ 0 :=
        one_sub_ne_zero_of_norm_lt_one (lt_of_le_of_lt hb.1 (by norm_num))
      have hne2 : 1 - (r : ℂ) ^ (k + M + 1) * Complex.exp (-u) ≠ 0 :=
        one_sub_ne_zero_of_norm_lt_one (lt_of_le_of_lt hb.2.1 (by norm_num))
      have hd1 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + M + 1) * Complex.exp z)) u := by
        unfold phi
        have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + M + 1) * Complex.exp z) u :=
          (differentiableAt_const _).mul Complex.differentiableAt_exp
        exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
          (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne1)
      have hd2 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-z))) u := by
        unfold phi
        have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + M + 1) * Complex.exp (-z)) u :=
          (differentiableAt_const _).mul differentiableAt_id.neg.cexp
        exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
          (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne2)
      exact (hd1.sub hd2).differentiableWithinAt
    · rw [Metric.mem_ball, dist_zero_right] at hu
      exact (hM k u hu.le).2.2
  have heq : Efun r = fun u => phi (Complex.exp u) +
      (∑ k ∈ Finset.range M, (phi ((r : ℂ) ^ (k + 1) * Complex.exp u) -
        phi ((r : ℂ) ^ (k + 1) * Complex.exp (-u)))) +
      ∑' k : ℕ, (phi ((r : ℂ) ^ (k + M + 1) * Complex.exp u) -
        phi ((r : ℂ) ^ (k + M + 1) * Complex.exp (-u))) := by
    ext u
    unfold Efun
    rw [← (Efun_summable hr0 hr1 u).sum_add_tsum_nat_add M]
    simp only [add_assoc]
  rw [heq]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hphi0 : DifferentiableAt ℂ (fun u => phi (Complex.exp u)) v := by
    unfold phi
    have hne : 1 - Complex.exp v ≠ 0 := by
      intro h
      have : Complex.exp v = (r : ℂ) ^ (0 : ℤ) := by rw [zpow_zero]; linear_combination -h
      exact hv 0 this
    exact (Complex.differentiableAt_exp.mul ((differentiableAt_const 1).add Complex.differentiableAt_exp)).div
      (((differentiableAt_const 1).sub Complex.differentiableAt_exp).pow 3) (pow_ne_zero 3 hne)
  have hfin : DifferentiableAt ℂ
      (fun u => ∑ k ∈ Finset.range M, (phi ((r : ℂ) ^ (k + 1) * Complex.exp u) -
        phi ((r : ℂ) ^ (k + 1) * Complex.exp (-u)))) v := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have hne1 : 1 - (r : ℂ) ^ (k + 1) * Complex.exp v ≠ 0 := by
      intro h
      have h1 : Complex.exp v = (r : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        have hpow_ne : (r : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hrne
        field_simp [hpow_ne]
        linear_combination -h
      exact hv (-((k + 1 : ℕ) : ℤ)) h1
    have hne2 : 1 - (r : ℂ) ^ (k + 1) * Complex.exp (-v) ≠ 0 := by
      intro h
      have h1 : Complex.exp v = (r : ℂ) ^ ((k + 1 : ℕ) : ℤ) := by
        rw [zpow_natCast]
        have hmul := congrArg (· * Complex.exp v) h
        simp only [zero_mul, sub_mul, one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one] at hmul
        linear_combination hmul
      exact hv ((k + 1 : ℕ) : ℤ) h1
    have hd1 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + 1) * Complex.exp z)) v := by
      unfold phi
      have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + 1) * Complex.exp z) v :=
        (differentiableAt_const _).mul Complex.differentiableAt_exp
      exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
        (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne1)
    have hd2 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + 1) * Complex.exp (-z))) v := by
      unfold phi
      have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + 1) * Complex.exp (-z)) v :=
        (differentiableAt_const _).mul differentiableAt_id.neg.cexp
      exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
        (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne2)
    exact hd1.sub hd2
  exact (hphi0.add hfin).add (htail_diff.differentiableAt (hUopen.mem_nhds hvU))

/-! ### Part 3: Removable singularity at `v = 0` and Liouville's theorem -/

private noncomputable def hlog (r : ℝ) (v : ℂ) : ℂ :=
  ∑' n : ℕ, (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp v) +
    Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-v)))

private lemma norm_exp_le_two_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.exp u‖ ≤ 2 := by
  rw [Complex.norm_exp]
  have hre : u.re ≤ 1 / 2 := le_trans (Complex.re_le_norm u) hu
  exact (Real.exp_le_exp.mpr hre).trans exp_half_le_two

private lemma Pfun_eq_phi_mul_exp {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) {v : ℂ}
    (hv : ‖v‖ < 1 / 4) (hv0 : 1 - Complex.exp v ≠ 0) :
    Pfun r v = phi (Complex.exp v) * Complex.exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) := by
  have hr1 : r < 1 := by linarith
  have hq_exp : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
      qPoch r (Complex.exp u) * qPoch r (Complex.exp u)⁻¹ = Complex.exp (hlog r u) := by
    intro u hu
    have he1 : ‖Complex.exp u‖ ≤ 2 := norm_exp_le_two_of_norm_le_half hu
    have he2 : ‖Complex.exp (-u)‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by rwa [norm_neg])
    have hrpow : ∀ n : ℕ, r ^ (n + 1) ≤ r := fun n => by
      rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
    have hb1 : ∀ n, 0 ≤ n → r ^ (n + 1) * ‖Complex.exp u‖ ≤ 1 / 2 := fun n _ => by
      have := hrpow n; nlinarith [pow_nonneg hr0.le (n + 1), norm_nonneg (Complex.exp u)]
    have hb2 : ∀ n, 0 ≤ n → r ^ (n + 1) * ‖(Complex.exp u)⁻¹‖ ≤ 1 / 2 := fun n _ => by
      rw [← Complex.exp_neg]; have := hrpow n
      nlinarith [pow_nonneg hr0.le (n + 1), norm_nonneg (Complex.exp (-u))]
    rw [qPoch_eq_tail hr0 hr1 0 hb1, qPoch_eq_tail hr0 hr1 0 hb2]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, add_zero, ← Complex.exp_neg]
    rw [← Complex.exp_add]
    congr 1
    have hs1 : Summable (fun n : ℕ => Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp u)) := by
      have hg : Summable (fun n : ℕ => 4 * r ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left (4 * r)).congr fun n => by rw [pow_succ']; ring
      refine Summable.of_norm_bounded hg fun n => ?_
      have hnw : ‖(r : ℂ) ^ (n + 1) * Complex.exp u‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]; exact hb1 n (Nat.zero_le n)
      calc ‖Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp u)‖
          ≤ 2 * ‖(r : ℂ) ^ (n + 1) * Complex.exp u‖ := norm_log_one_sub_le hnw
        _ = 2 * (r ^ (n + 1) * ‖Complex.exp u‖) := by rw [norm_ofReal_pow_mul hr0.le]
        _ ≤ 4 * r ^ (n + 1) := by nlinarith [pow_nonneg hr0.le (n + 1)]
    have hs2 : Summable (fun n : ℕ => Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-u))) := by
      have hg : Summable (fun n : ℕ => 4 * r ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left (4 * r)).congr fun n => by rw [pow_succ']; ring
      refine Summable.of_norm_bounded hg fun n => ?_
      have hnw : ‖(r : ℂ) ^ (n + 1) * Complex.exp (-u)‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]
        have := hrpow n; nlinarith [pow_nonneg hr0.le (n + 1), norm_nonneg (Complex.exp (-u))]
      calc ‖Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-u))‖
          ≤ 2 * ‖(r : ℂ) ^ (n + 1) * Complex.exp (-u)‖ := norm_log_one_sub_le hnw
        _ = 2 * (r ^ (n + 1) * ‖Complex.exp (-u)‖) := by rw [norm_ofReal_pow_mul hr0.le]
        _ ≤ 4 * r ^ (n + 1) := by nlinarith [pow_nonneg hr0.le (n + 1)]
    exact (hs1.tsum_add hs2).symm
  have h0 := hq_exp 0 (by simp)
  simp only [Complex.exp_zero, inv_one, ← sq] at h0
  have hv1 := hq_exp v (by linarith)
  have hv2 := hq_exp (2 * v) (by rw [norm_mul, Complex.norm_ofNat]; linarith)
  unfold Pfun thetaP phi
  rw [mul_assoc (1 - Complex.exp (2 * v)), hv2, mul_assoc (1 - Complex.exp v), hv1]
  have h6 : (qPoch r 1) ^ 6 = Complex.exp (3 * hlog r 0) := by
    calc (qPoch r 1) ^ 6 = ((qPoch r 1) ^ 2) ^ 3 := by ring
      _ = (Complex.exp (hlog r 0)) ^ 3 := by rw [h0]
      _ = Complex.exp (3 * hlog r 0) := by rw [← Complex.exp_nat_mul]; push_cast; rfl
  have h4 : (Complex.exp (hlog r v)) ^ 4 = Complex.exp (4 * hlog r v) := by
    rw [← Complex.exp_nat_mul]; push_cast; rfl
  have hexp2 : 1 - Complex.exp (2 * v) = (1 - Complex.exp v) * (1 + Complex.exp v) := by
    rw [two_mul, Complex.exp_add]; ring
  rw [h6, mul_pow, h4, hexp2]
  have hexp_sub : Complex.exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) =
      Complex.exp (3 * hlog r 0) * Complex.exp (hlog r (2 * v)) / Complex.exp (4 * hlog r v) := by
    rw [Complex.exp_sub, Complex.exp_add]
  rw [hexp_sub]
  have hne_exp : Complex.exp (4 * hlog r v) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hv0, hne_exp]

private lemma norm_exp_sub_one_le_mul_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have htsum : Complex.exp z - 1 = ∑' n : ℕ, z ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    have hexp : Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp, (NormedSpace.expSeries_div_summable z).tsum_eq_zero_add]
    simp
  rw [htsum]
  have hs1 : Summable (fun n : ℕ => ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖z‖)
  have hle : ‖∑' n : ℕ, z ^ (n + 1) / ((n + 1).factorial : ℂ)‖ ≤
      ∑' n : ℕ, ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    refine (norm_tsum_le_tsum_norm (hs1.congr fun n => by simp [norm_div, norm_pow])).trans
      (le_of_eq (tsum_congr fun n => by simp [norm_div, norm_pow]))
  refine hle.trans ?_
  have hterm : ∀ n : ℕ, ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      ‖z‖ * (‖z‖ ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    refine div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hs2 : Summable (fun n : ℕ => ‖z‖ * (‖z‖ ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖z‖).mul_left ‖z‖
  calc ∑' n : ℕ, ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)
      ≤ ∑' n : ℕ, ‖z‖ * (‖z‖ ^ n / (n.factorial : ℝ)) := hs1.tsum_le_tsum hterm hs2
    _ = ‖z‖ * ∑' n : ℕ, ‖z‖ ^ n / (n.factorial : ℝ) := tsum_mul_left
    _ = ‖z‖ * Real.exp ‖z‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma log_one_sub_eq_neg_tsum {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 - w) = -(∑' m : ℕ, w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
  have h := Complex.hasSum_taylorSeries_neg_log (z := w) hw
  have hts : (∑' n : ℕ, w ^ n / (n : ℂ)) = ∑' m : ℕ, w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
    rw [h.summable.tsum_eq_zero_add]
    simp
  rw [← hts, h.tsum_eq, neg_neg]

private lemma psi_single_term_bound {a : ℝ} (ha0 : 0 < a) (ha8 : a < 1 / 8) {v : ℂ}
    (hv : ‖v‖ ≤ 1 / 4) :
    ‖3 * (Complex.log (1 - (a : ℂ) * Complex.exp 0) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-0))) +
      (Complex.log (1 - (a : ℂ) * Complex.exp (2 * v)) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-(2 * v)))) -
      4 * (Complex.log (1 - (a : ℂ) * Complex.exp v) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-v)))‖ ≤
    (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1))) * (16 * ‖v‖ ^ 4) := by
  have he1 : ‖Complex.exp v‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by linarith)
  have he2 : ‖Complex.exp (-v)‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by rw [norm_neg]; linarith)
  have he3 : ‖Complex.exp (2 * v)‖ ≤ 2 :=
    norm_exp_le_two_of_norm_le_half (by rw [norm_mul, Complex.norm_ofNat]; linarith)
  have he4 : ‖Complex.exp (-(2 * v))‖ ≤ 2 :=
    norm_exp_le_two_of_norm_le_half (by rw [norm_neg, norm_mul, Complex.norm_ofNat]; linarith)
  have hna : ∀ u : ℂ, ‖u‖ ≤ 2 → ‖(a : ℂ) * u‖ < 1 := fun u hu => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]; nlinarith [norm_nonneg u]
  have hls : ∀ u : ℂ, ‖u‖ ≤ 2 →
      Summable (fun m : ℕ => ((a : ℂ) * u) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := fun u hu => by
    have hg : Summable (fun m : ℕ => (a * 2) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (r := a * 2) (by positivity) (by nlinarith)).mul_left (a * 2)).congr fun m => by rw [pow_succ']
    refine Summable.of_norm_bounded hg fun m => ?_
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hm1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
    calc (a * ‖u‖) ^ (m + 1) / ‖((m + 1 : ℕ) : ℂ)‖
        ≤ (a * ‖u‖) ^ (m + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by positivity) hm1
      _ = (a * ‖u‖) ^ (m + 1) := div_one _
      _ ≤ (a * 2) ^ (m + 1) := pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg u]) _
  have hs0 := hls 1 (by simp)
  have hs1 := hls (Complex.exp v) he1
  have hs2 := hls (Complex.exp (-v)) he2
  have hs3 := hls (Complex.exp (2 * v)) he3
  have hs4 := hls (Complex.exp (-(2 * v))) he4
  have hlog0 : Complex.log (1 - (a : ℂ) * Complex.exp 0) =
      -(∑' m : ℕ, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
    rw [Complex.exp_zero]; exact log_one_sub_eq_neg_tsum (hna 1 (by simp))
  have hlog0' : Complex.log (1 - (a : ℂ) * Complex.exp (-0)) =
      -(∑' m : ℕ, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
    rw [neg_zero, Complex.exp_zero]; exact log_one_sub_eq_neg_tsum (hna 1 (by simp))
  have hlog1 := log_one_sub_eq_neg_tsum (hna _ he1)
  have hlog2 := log_one_sub_eq_neg_tsum (hna _ he2)
  have hlog3 := log_one_sub_eq_neg_tsum (hna _ he3)
  have hlog4 := log_one_sub_eq_neg_tsum (hna _ he4)
  have hcomb : 3 * (Complex.log (1 - (a : ℂ) * Complex.exp 0) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-0))) +
      (Complex.log (1 - (a : ℂ) * Complex.exp (2 * v)) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-(2 * v)))) -
      4 * (Complex.log (1 - (a : ℂ) * Complex.exp v) +
        Complex.log (1 - (a : ℂ) * Complex.exp (-v))) =
      -(∑' m : ℕ, (a : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
        (Complex.exp (((m + 1 : ℕ) : ℂ) * v / 2) -
          Complex.exp (-(((m + 1 : ℕ) : ℂ) * v / 2))) ^ 4) := by
    rw [hlog0, hlog0', hlog1, hlog2, hlog3, hlog4]
    have hsA := (hs0.add hs0).mul_left 3
    have hsB := hs3.add hs4
    have hsC := (hs1.add hs2).mul_left 4
    have hsum_eq : 3 * (-(∑' m, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
          -(∑' m, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) +
        (-(∑' m, ((a : ℂ) * Complex.exp (2 * v)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
          -(∑' m, ((a : ℂ) * Complex.exp (-(2 * v))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) -
        4 * (-(∑' m, ((a : ℂ) * Complex.exp v) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
          -(∑' m, ((a : ℂ) * Complex.exp (-v)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) =
        -(3 * ((∑' m, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
            (∑' m, ((a : ℂ) * 1) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) +
          ((∑' m, ((a : ℂ) * Complex.exp (2 * v)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
            (∑' m, ((a : ℂ) * Complex.exp (-(2 * v))) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) -
          4 * ((∑' m, ((a : ℂ) * Complex.exp v) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) +
            (∑' m, ((a : ℂ) * Complex.exp (-v)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)))) := by ring
    rw [hsum_eq, ← hs0.tsum_add hs0, ← hs3.tsum_add hs4, ← hs1.tsum_add hs2,
      ← tsum_mul_left, ← tsum_mul_left, ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_sub hsC]
    congr 1
    refine tsum_congr fun m => ?_
    set u : ℂ := ((m + 1 : ℕ) : ℂ) * v / 2
    have hu1 : (Complex.exp v) ^ (m + 1) = Complex.exp (2 * u) := by
      rw [← Complex.exp_nat_mul]; congr 1; simp [u]; ring
    have hu2 : (Complex.exp (-v)) ^ (m + 1) = Complex.exp (-2 * u) := by
      rw [← Complex.exp_nat_mul]; congr 1; simp [u]; ring
    have hu3 : (Complex.exp (2 * v)) ^ (m + 1) = Complex.exp (4 * u) := by
      rw [← Complex.exp_nat_mul]; congr 1; simp [u]; ring
    have hu4 : (Complex.exp (-(2 * v))) ^ (m + 1) = Complex.exp (-4 * u) := by
      rw [← Complex.exp_nat_mul]; congr 1; simp [u]; ring
    have hp2 : Complex.exp (2 * u) = Complex.exp u ^ 2 := by rw [two_mul, Complex.exp_add, sq]
    have hp4 : Complex.exp (4 * u) = Complex.exp u ^ 4 := by
      rw [show 4 * u = 2 * u + 2 * u by ring, Complex.exp_add, hp2]; ring
    have hm2 : Complex.exp (-2 * u) = Complex.exp (-u) ^ 2 := by
      rw [show -2 * u = (-u) + (-u) by ring, Complex.exp_add, sq]
    have hm4 : Complex.exp (-4 * u) = Complex.exp (-u) ^ 4 := by
      rw [show -4 * u = (-2 * u) + (-2 * u) by ring, Complex.exp_add, hm2]; ring
    have hprod1 : Complex.exp u * Complex.exp (-u) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, one_pow, hu1, hu2, hu3, hu4,
      hp2, hp4, hm2, hm4]
    linear_combination
      ((a : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) *
        ((4 * Complex.exp u ^ 2 + 4 * Complex.exp (-u) ^ 2 - 6 * (Complex.exp u * Complex.exp (-u) + 1)) * hprod1)
  rw [hcomb, norm_neg]
  have hq_lt : a * Real.exp (1 / 2) < 1 / 4 := by nlinarith [exp_half_le_two, Real.exp_pos (1 / 2)]
  have hs_real : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1))) := by
    have hr_geom : Summable (fun m : ℕ => (m : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 3 (by
        rw [Real.norm_of_nonneg (by positivity)]; linarith)
    exact ((summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ m) 1).mpr hr_geom).congr fun m => by push_cast; ring
  have hterm_m : ∀ m : ℕ, ‖(a : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
      (Complex.exp (((m + 1 : ℕ) : ℂ) * v / 2) -
        Complex.exp (-(((m + 1 : ℕ) : ℂ) * v / 2))) ^ 4‖ ≤
      ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1)) * (16 * ‖v‖ ^ 4) := by
    intro m
    set u : ℂ := ((m + 1 : ℕ) : ℂ) * v / 2
    have hnu : ‖u‖ = (m + 1 : ℝ) * ‖v‖ / 2 := by
      rw [show u = ((m + 1 : ℕ) : ℂ) * v / 2 from rfl, norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      push_cast; rfl
    have hnu_bound : ‖u‖ ≤ (m + 1 : ℝ) / 8 := by rw [hnu]; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith [norm_nonneg v]
    have hdiff : ‖Complex.exp u - Complex.exp (-u)‖ ≤ 2 * ((m + 1 : ℝ) * ‖v‖) * Real.exp ((m + 1 : ℝ) / 8) := by
      have htri : Complex.exp u - Complex.exp (-u) = (Complex.exp u - 1) - (Complex.exp (-u) - 1) := by ring
      rw [htri]
      have h1 := norm_exp_sub_one_le_mul_exp u
      have h2 := norm_exp_sub_one_le_mul_exp (-u)
      rw [norm_neg] at h2
      have hexp_le : Real.exp ‖u‖ ≤ Real.exp ((m + 1 : ℝ) / 8) := Real.exp_le_exp.mpr hnu_bound
      calc ‖(Complex.exp u - 1) - (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp u - 1‖ + ‖Complex.exp (-u) - 1‖ := norm_sub_le _ _
        _ ≤ ‖u‖ * Real.exp ‖u‖ + ‖u‖ * Real.exp ‖u‖ := add_le_add h1 h2
        _ = 2 * ‖u‖ * Real.exp ‖u‖ := by ring
        _ ≤ 2 * ((m + 1 : ℝ) * ‖v‖ / 2) * Real.exp ((m + 1 : ℝ) / 8) := by
            rw [hnu] at hexp_le ⊢; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ 2 * ((m + 1 : ℝ) * ‖v‖) * Real.exp ((m + 1 : ℝ) / 8) := by
            have : 0 ≤ (m + 1 : ℝ) * ‖v‖ * Real.exp ((m + 1 : ℝ) / 8) := by positivity
            linarith
    have hpow4 : ‖Complex.exp u - Complex.exp (-u)‖ ^ 4 ≤
        16 * (m + 1 : ℝ) ^ 4 * ‖v‖ ^ 4 * (Real.exp (1 / 2)) ^ (m + 1) := by
      have h4 := pow_le_pow_left₀ (norm_nonneg _) hdiff 4
      have hexp4 : (Real.exp ((m + 1 : ℝ) / 8)) ^ 4 = (Real.exp (1 / 2)) ^ (m + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      calc ‖Complex.exp u - Complex.exp (-u)‖ ^ 4
          ≤ (2 * ((m + 1 : ℝ) * ‖v‖) * Real.exp ((m + 1 : ℝ) / 8)) ^ 4 := h4
        _ = 16 * (m + 1 : ℝ) ^ 4 * ‖v‖ ^ 4 * (Real.exp ((m + 1 : ℝ) / 8)) ^ 4 := by ring
        _ = 16 * (m + 1 : ℝ) ^ 4 * ‖v‖ ^ 4 * (Real.exp (1 / 2)) ^ (m + 1) := by rw [hexp4]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      Complex.norm_natCast, norm_pow]
    push_cast
    have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    calc a ^ (m + 1) / (m + 1 : ℝ) * ‖Complex.exp u - Complex.exp (-u)‖ ^ 4
        ≤ a ^ (m + 1) / (m + 1 : ℝ) * (16 * (m + 1 : ℝ) ^ 4 * ‖v‖ ^ 4 * (Real.exp (1 / 2)) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1)) * (16 * ‖v‖ ^ 4) := by
          rw [mul_pow]; field_simp [hmpos.ne']
  have hs_rhs := hs_real.mul_right (16 * ‖v‖ ^ 4)
  have hs_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_m hs_rhs
  calc ‖∑' m : ℕ, (a : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
          (Complex.exp (((m + 1 : ℕ) : ℂ) * v / 2) -
            Complex.exp (-(((m + 1 : ℕ) : ℂ) * v / 2))) ^ 4‖
      ≤ ∑' m : ℕ, ‖(a : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ) *
          (Complex.exp (((m + 1 : ℕ) : ℂ) * v / 2) -
            Complex.exp (-(((m + 1 : ℕ) : ℂ) * v / 2))) ^ 4‖ := norm_tsum_le_tsum_norm hs_n
    _ ≤ ∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1)) * (16 * ‖v‖ ^ 4) :=
        hs_n.tsum_le_tsum hterm_m hs_rhs
    _ = (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (a * Real.exp (1 / 2)) ^ (m + 1))) * (16 * ‖v‖ ^ 4) :=
        tsum_mul_right

private lemma psi_div_cube_tendsto_zero {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    Tendsto (fun v : ℂ => (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) / v ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  have hr1 : r < 1 := by linarith
  have hq_base : r * Real.exp (1 / 2) < 1 / 4 := by nlinarith [exp_half_le_two, Real.exp_pos (1 / 2)]
  have hs_base : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 3 * (r * Real.exp (1 / 2)) ^ (m + 1))) := by
    have h0 : Summable (fun m : ℕ => (m : ℝ) ^ 3 * (r * Real.exp (1 / 2)) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 3 (by
        rw [Real.norm_of_nonneg (by positivity)]; linarith)
    exact ((summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ 3 * (r * Real.exp (1 / 2)) ^ m) 1).mpr h0).congr fun m => by push_cast; ring
  have hbound_n : ∀ n : ℕ,
      (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) ≤
      r ^ n * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r * Real.exp (1 / 2)) ^ (m + 1))) := by
    intro n
    have hrn : r ^ (n + 1) ≤ r := by
      rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
    have hs_n : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) := by
      have h0 : Summable (fun m : ℕ => (m : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one 3 (by
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [exp_half_le_two, Real.exp_pos (1 / 2)])
      exact ((summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ m) 1).mpr h0).congr fun m => by push_cast; ring
    rw [← tsum_mul_left]
    refine hs_n.tsum_le_tsum (fun m => ?_) (hs_base.mul_left _)
    have hpow_le : (r ^ (n + 1)) ^ (m + 1) ≤ r ^ n * r ^ (m + 1) := by
      rw [pow_succ r n, mul_pow]
      have h1 : (r ^ n) ^ (m + 1) ≤ r ^ n := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (pow_nonneg hr0.le n)
          (pow_le_one₀ (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le))
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le _)
    rw [mul_pow, mul_pow]
    have hpos : 0 ≤ (m + 1 : ℝ) ^ 3 * (Real.exp (1 / 2)) ^ (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow_le hpos]
  let M_const : ℝ := 16 * ∑' n : ℕ, ∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))
  have hsum_M : Summable (fun n : ℕ => ∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => by positivity) hbound_n
      ((summable_geometric_of_lt_one hr0.le hr1).mul_right _)
  have hpsi_le : ∀ v : ℂ, ‖v‖ ≤ 1 / 4 →
      ‖3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v‖ ≤ M_const * ‖v‖ ^ 4 := by
    intro v hv
    have hs_hlog : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
        Summable (fun n : ℕ => Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp u) +
          Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-u))) := fun u hu => by
      have he1 : ‖Complex.exp u‖ ≤ 2 := norm_exp_le_two_of_norm_le_half hu
      have he2 : ‖Complex.exp (-u)‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by rwa [norm_neg])
      have hg : Summable (fun n : ℕ => 8 * r ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left (8 * r)).congr fun n => by rw [pow_succ']; ring
      refine Summable.of_norm_bounded hg fun n => ?_
      have hrpow : r ^ (n + 1) ≤ r := by
        rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      have hb1 : ‖(r : ℂ) ^ (n + 1) * Complex.exp u‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (n + 1), norm_nonneg (Complex.exp u)]
      have hb2 : ‖(r : ℂ) ^ (n + 1) * Complex.exp (-u)‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (n + 1), norm_nonneg (Complex.exp (-u))]
      calc ‖Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp u) +
              Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-u))‖
          ≤ 2 * ‖(r : ℂ) ^ (n + 1) * Complex.exp u‖ + 2 * ‖(r : ℂ) ^ (n + 1) * Complex.exp (-u)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_log_one_sub_le hb1) (norm_log_one_sub_le hb2))
        _ ≤ 8 * r ^ (n + 1) := by
            rw [norm_ofReal_pow_mul hr0.le, norm_ofReal_pow_mul hr0.le]
            nlinarith [pow_nonneg hr0.le (n + 1)]
    have hs0 := hs_hlog 0 (by simp)
    have hs1 := hs_hlog v (by linarith)
    have hs2 := hs_hlog (2 * v) (by rw [norm_mul, Complex.norm_ofNat]; linarith)
    have hcomb_tsum : 3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v =
        ∑' n : ℕ, (3 * (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp 0) +
              Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-0))) +
            (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (2 * v)) +
              Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-(2 * v)))) -
            4 * (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp v) +
              Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-v)))) := by
      unfold hlog
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left 3).tsum_add hs2,
        ← ((hs0.mul_left 3).add hs2).tsum_sub (hs1.mul_left 4)]
    rw [hcomb_tsum]
    have hterm_n : ∀ n : ℕ, ‖3 * (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp 0) +
          Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-0))) +
        (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (2 * v)) +
          Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-(2 * v)))) -
        4 * (Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp v) +
          Complex.log (1 - (r : ℂ) ^ (n + 1) * Complex.exp (-v)))‖ ≤
        (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) * (16 * ‖v‖ ^ 4) := by
      intro n
      have hrn : r ^ (n + 1) < 1 / 8 := by
        have : r ^ (n + 1) ≤ r := by
          rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
        linarith
      simpa [Complex.ofReal_pow] using psi_single_term_bound (pow_pos hr0 (n + 1)) hrn hv
    have hsr := hsum_M.mul_right (16 * ‖v‖ ^ 4)
    have hs_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_n hsr
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_n
      _ ≤ ∑' n : ℕ, (∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) *
            (16 * ‖v‖ ^ 4) := hs_n.tsum_le_tsum hterm_n hsr
      _ = (∑' n : ℕ, ∑' m : ℕ, ((m + 1 : ℝ) ^ 3 * (r ^ (n + 1) * Real.exp (1 / 2)) ^ (m + 1))) *
            (16 * ‖v‖ ^ 4) := tsum_mul_right
      _ = M_const * ‖v‖ ^ 4 := by dsimp only [M_const]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hMnn : 0 ≤ M_const := mul_nonneg (by norm_num)
    (tsum_nonneg fun n => tsum_nonneg fun m => by positivity)
  let δ : ℝ := min (1 / 4) (ε / (M_const + 1))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδpos),
    self_mem_nhdsWithin] with v hv hvne
  rw [Metric.mem_ball, dist_zero_right] at hv
  rw [mem_compl_iff, mem_singleton_iff] at hvne
  rw [dist_zero_right, norm_div, norm_pow]
  have hle := hpsi_le v (le_trans hv.le (min_le_left _ _))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hdiv : M_const * ‖v‖ ^ 4 / ‖v‖ ^ 3 = M_const * ‖v‖ := by field_simp [hvpos.ne']
  have h1 : ‖3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v‖ / ‖v‖ ^ 3 ≤ M_const * ‖v‖ := by
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hle (by positivity)
  have h2 : M_const * ‖v‖ < ε := by
    have hlt : ‖v‖ < ε / (M_const + 1) := lt_of_lt_of_le hv (min_le_right _ _)
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < M_const + 1)).mp hlt
    nlinarith
  linarith

private lemma Efun_sub_Pfun_tendsto_zero {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    Tendsto (fun v : ℂ => Efun r v - Pfun r v) (𝓝[≠] 0) (𝓝 0) := by
  have hr4 : r < 1 / 4 := by linarith
  have hr1 : r < 1 := by linarith
  have htail_cont : ContinuousAt
      (fun v : ℂ => ∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
        phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v)))) 0 := by
    let U : Set ℂ := Metric.ball 0 (1 / 4)
    have hUopen : IsOpen U := Metric.isOpen_ball
    have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
    have hle : ∀ (k : ℕ) (v : ℂ), v ∈ U →
        ‖phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
          phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v))‖ ≤ 48 * r ^ (k + 1) := by
      intro k v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have he1 : ‖Complex.exp v‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by linarith)
      have he2 : ‖Complex.exp (-v)‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by rw [norm_neg]; linarith)
      have hrpow : r ^ (k + 1) ≤ r := by
        rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      have hb1 : ‖(r : ℂ) ^ (k + 1) * Complex.exp v‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (k + 1), norm_nonneg (Complex.exp v)]
      have hb2 : ‖(r : ℂ) ^ (k + 1) * Complex.exp (-v)‖ ≤ 1 / 2 := by
        rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (k + 1), norm_nonneg (Complex.exp (-v))]
      calc ‖phi ((r : ℂ) ^ (k + 1) * Complex.exp v) - phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v))‖
          ≤ 12 * ‖(r : ℂ) ^ (k + 1) * Complex.exp v‖ + 12 * ‖(r : ℂ) ^ (k + 1) * Complex.exp (-v)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_phi_le hb1) (norm_phi_le hb2))
        _ ≤ 48 * r ^ (k + 1) := by
            rw [norm_ofReal_pow_mul hr0.le, norm_ofReal_pow_mul hr0.le]
            nlinarith [pow_nonneg hr0.le (k + 1)]
    have hsumU : Summable (fun k : ℕ => 48 * r ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (48 * r)).congr fun k => by rw [pow_succ']; ring
    have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ
        (fun v => phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
          phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v))) U := by
      intro k v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      have he1 : ‖Complex.exp v‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by linarith)
      have he2 : ‖Complex.exp (-v)‖ ≤ 2 := norm_exp_le_two_of_norm_le_half (by rw [norm_neg]; linarith)
      have hrpow : r ^ (k + 1) ≤ r := by
        rw [pow_succ']; exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      have hne1 : 1 - (r : ℂ) ^ (k + 1) * Complex.exp v ≠ 0 :=
        one_sub_ne_zero_of_norm_lt_one (by
          rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (k + 1), norm_nonneg (Complex.exp v)])
      have hne2 : 1 - (r : ℂ) ^ (k + 1) * Complex.exp (-v) ≠ 0 :=
        one_sub_ne_zero_of_norm_lt_one (by
          rw [norm_ofReal_pow_mul hr0.le]; nlinarith [pow_nonneg hr0.le (k + 1), norm_nonneg (Complex.exp (-v))])
      have hd1 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + 1) * Complex.exp z)) v := by
        unfold phi
        have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + 1) * Complex.exp z) v :=
          (differentiableAt_const _).mul Complex.differentiableAt_exp
        exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
          (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne1)
      have hd2 : DifferentiableAt ℂ (fun z => phi ((r : ℂ) ^ (k + 1) * Complex.exp (-z))) v := by
        unfold phi
        have hlin : DifferentiableAt ℂ (fun z => (r : ℂ) ^ (k + 1) * Complex.exp (-z)) v :=
          (differentiableAt_const _).mul differentiableAt_id.neg.cexp
        exact (hlin.mul ((differentiableAt_const 1).add hlin)).div
          (((differentiableAt_const 1).sub hlin).pow 3) (pow_ne_zero 3 hne2)
      exact (hd1.sub hd2).differentiableWithinAt
    exact ((differentiableOn_tsum_of_summable_norm hsumU hdiff_k hUopen hle).differentiableAt
      (hUopen.mem_nhds h0U)).continuousAt
  have htail_zero : Tendsto (fun v : ℂ => ∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * Complex.exp v) -
      phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v)))) (𝓝[≠] 0) (𝓝 0) := by
    have h0val : (∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * Complex.exp 0) -
        phi ((r : ℂ) ^ (k + 1) * Complex.exp (-0)))) = 0 := by simp
    have ht := htail_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))
    rwa [h0val] at ht
  have hv3_phi : Tendsto (fun v : ℂ => v ^ 3 * phi (Complex.exp v)) (𝓝[≠] 0) (𝓝 (-2)) := by
    have hslope : Tendsto (fun v : ℂ => (Complex.exp v - 1) / v) (𝓝[≠] 0) (𝓝 1) := by
      have h := Complex.hasDerivAt_exp 0
      rw [hasDerivAt_iff_tendsto_slope_zero] at h
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hinv : Tendsto (fun v : ℂ => v / (1 - Complex.exp v)) (𝓝[≠] 0) (𝓝 (-1)) := by
      have h1 : Tendsto (fun v : ℂ => -((Complex.exp v - 1) / v)⁻¹) (𝓝[≠] 0) (𝓝 (-(1 : ℂ)⁻¹)) :=
        (hslope.inv₀ (by norm_num)).neg
      simp only [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [mem_compl_iff, mem_singleton_iff] at hv
      by_cases h1e : 1 - Complex.exp v = 0
      · have he : Complex.exp v - 1 = 0 := by linear_combination -h1e
        simp [h1e, he]
      · have he : Complex.exp v - 1 ≠ 0 := fun h => h1e (by linear_combination -h)
        field_simp [hv, h1e, he]; ring
    have hexp0 : Tendsto (fun v : ℂ => Complex.exp v * (1 + Complex.exp v)) (𝓝[≠] 0) (𝓝 2) := by
      have hc : ContinuousAt (fun v : ℂ => Complex.exp v * (1 + Complex.exp v)) 0 :=
        Complex.continuous_exp.continuousAt.mul (continuousAt_const.add Complex.continuous_exp.continuousAt)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))
      simpa [Complex.exp_zero, show (1 : ℂ) + 1 = 2 by ring] using ht
    have hprod := hexp0.mul (hinv.pow 3)
    have hval : (2 : ℂ) * (-1) ^ 3 = -2 := by norm_num
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v _
    unfold phi
    rw [div_pow]
    ring
  have hexp_psi : Tendsto
      (fun v : ℂ => (1 - Complex.exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v)) / v ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
    have hpsi0 := psi_div_cube_tendsto_zero hr0 hr8
    have hpsi_to0 : Tendsto (fun v : ℂ => 3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) (𝓝[≠] 0) (𝓝 0) := by
      have hv3 : Tendsto (fun v : ℂ => v ^ 3) (𝓝[≠] 0) (𝓝 (0 ^ 3)) :=
        ((continuousAt_id (x := (0 : ℂ))).pow 3).tendsto.mono_left nhdsWithin_le_nhds
      have h1 := hpsi0.mul hv3
      rw [zero_mul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [mem_compl_iff, mem_singleton_iff] at hv
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hv)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hpsi_to0) (1 : ℝ) (by norm_num)
    have h2 := (Metric.tendsto_nhds.mp hpsi0) (ε / 3) (by positivity)
    filter_upwards [h1, h2] with v hv1 hv2
    rw [dist_zero_right] at hv1 hv2 ⊢
    rw [norm_div, norm_sub_rev]
    have hbound := norm_exp_sub_one_le_mul_exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v)
    have hexp3 : Real.exp ‖3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v‖ ≤ 3 :=
      (Real.exp_le_exp.mpr hv1.le).trans (by linarith [Real.exp_one_lt_d9])
    have hnum : ‖Complex.exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) - 1‖ ≤
        3 * ‖3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v‖ := by
      nlinarith [norm_nonneg (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v)]
    rw [norm_div] at hv2
    have hdiv : ‖Complex.exp (3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v) - 1‖ / ‖v ^ 3‖ ≤
        3 * (‖3 * hlog r 0 + hlog r (2 * v) - 4 * hlog r v‖ / ‖v ^ 3‖) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
    linarith
  have hmain0 : Tendsto (fun v : ℂ => phi (Complex.exp v) - Pfun r v) (𝓝[≠] 0) (𝓝 0) := by
    have hprod := hv3_phi.mul hexp_psi
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)),
      self_mem_nhdsWithin] with v hv hvne
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [mem_compl_iff, mem_singleton_iff] at hvne
    have h1e : 1 - Complex.exp v ≠ 0 := by
      intro h
      have heq : Complex.exp v = 1 := by linear_combination -h
      rcases Complex.exp_eq_one_iff.mp heq with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro hk0; subst hk0; simp at hk; exact hvne hk
      have hnorm : ‖v‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    rw [Pfun_eq_phi_mul_exp hr0 hr4 hv h1e]
    have hv3ne : v ^ 3 ≠ 0 := pow_ne_zero 3 hvne
    field_simp [hv3ne]
  have hsum := hmain0.add htail_zero
  rw [add_zero] at hsum
  refine hsum.congr fun v => ?_
  unfold Efun
  ring

open Classical in
private noncomputable def Ffun (r : ℝ) (v : ℂ) : ℂ :=
  if ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m then 0 else Efun r v - Pfun r v

private lemma lattice_add_two_pi_I (r : ℝ) (v : ℂ) :
    (∃ m : ℤ, Complex.exp (v + 2 * Real.pi * Complex.I) = (r : ℂ) ^ m) ↔
    (∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m) := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma lattice_add_log_r {r : ℝ} (hr0 : 0 < r) (v : ℂ) :
    (∃ m : ℤ, Complex.exp (v + (Real.log r : ℂ)) = (r : ℂ) ^ m) ↔
    (∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m) := by
  have hlr : Complex.exp (Real.log r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr0]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [Complex.exp_add, hlr]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - 1, ?_⟩
    rw [zpow_sub_one₀ hrne]
    have := congrArg (· * (r : ℂ)⁻¹) hm
    simpa [mul_assoc, mul_inv_cancel₀ hrne] using this
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [zpow_add_one₀ hrne, hm]

private lemma Ffun_add_two_pi_I (r : ℝ) (v : ℂ) :
    Ffun r (v + 2 * Real.pi * Complex.I) = Ffun r v := by
  unfold Ffun
  rw [Efun_add_two_pi_I, Pfun_add_two_pi_I]
  by_cases h : ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m
  · rw [if_pos ((lattice_add_two_pi_I r v).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((lattice_add_two_pi_I r v).mp h')), if_neg h]

private lemma Ffun_add_log_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) :
    Ffun r (v + (Real.log r : ℂ)) = Ffun r v := by
  unfold Ffun
  rw [Efun_add_log_r hr0 hr1, Pfun_add_log_r hr0 hr1]
  by_cases h : ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m
  · rw [if_pos ((lattice_add_log_r hr0 v).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((lattice_add_log_r hr0 v).mp h')), if_neg h]

private lemma Ffun_add_int_periods {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) (m n : ℤ) :
    Ffun r (v + (m : ℂ) * (Real.log r : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)) = Ffun r v := by
  have h1 : ∀ k : ℤ, ∀ u : ℂ, Ffun r (u + (k : ℂ) * (2 * Real.pi * Complex.I)) = Ffun r u := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ a ih =>
      intro u
      have hrew : u + (((a : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          (u + ((a : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hrew, Ffun_add_two_pi_I, ih]
    | pred a ih =>
      intro u
      have := Ffun_add_two_pi_I r (u + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
      have hrew : u + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
          u + ((-(a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hrew] at this
      rw [← this, ih]
  have h2 : ∀ k : ℤ, ∀ u : ℂ, Ffun r (u + (k : ℂ) * (Real.log r : ℂ)) = Ffun r u := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ a ih =>
      intro u
      have hrew : u + (((a : ℤ) + 1 : ℤ) : ℂ) * (Real.log r : ℂ) =
          (u + ((a : ℤ) : ℂ) * (Real.log r : ℂ)) + (Real.log r : ℂ) := by
        push_cast; ring
      rw [hrew, Ffun_add_log_r hr0 hr1, ih]
    | pred a ih =>
      intro u
      have := Ffun_add_log_r hr0 hr1 (u + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (Real.log r : ℂ))
      have hrew : u + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (Real.log r : ℂ) + (Real.log r : ℂ) =
          u + ((-(a : ℤ) : ℤ) : ℂ) * (Real.log r : ℂ) := by push_cast; ring
      rw [hrew] at this
      rw [← this, ih]
  rw [h1, h2]

private lemma exp_eq_r_zpow_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : ℂ) :
    (∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m) ↔
    ∃ m n : ℤ, v = (m : ℂ) * (Real.log r : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
  have hlr : ∀ m : ℤ, (r : ℂ) ^ m = Complex.exp ((m : ℂ) * (Real.log r : ℂ)) := by
    intro m
    rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hr0]
  constructor
  · rintro ⟨m, hm⟩
    rw [hlr m, Complex.exp_eq_exp_iff_exists_int] at hm
    rcases hm with ⟨n, hn⟩
    exact ⟨m, n, by linear_combination hn⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨m, ?_⟩
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← hlr m]

private lemma Ffun_differentiable {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    Differentiable ℂ (Ffun r) := by
  have hr1 : r < 1 := by linarith
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlat_discrete : ∀ v0 : ℂ, ∃ ρ > 0,
      ∀ v ∈ Metric.ball v0 ρ, v ≠ v0 → ¬ ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m := by
    intro v0
    by_cases hv0 : ∃ m : ℤ, Complex.exp v0 = (r : ℂ) ^ m
    · rcases (exp_eq_r_zpow_iff hr0 hr1 v0).mp hv0 with ⟨m0, n0, rfl⟩
      let ρ : ℝ := min (-Real.log r / 2) (Real.pi / 2)
      refine ⟨ρ, lt_min (by linarith) (by linarith [Real.pi_pos]), fun v hv hne hl => ?_⟩
      rcases (exp_eq_r_zpow_iff hr0 hr1 v).mp hl with ⟨m, n, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hre : |((m - m0 : ℤ) : ℝ) * Real.log r| < -Real.log r / 2 := by
        have h1 := (Complex.abs_re_le_norm _).trans_lt (lt_of_lt_of_le hv (min_le_left _ _))
        have h2 : (((m : ℂ) * (Real.log r : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)) -
            ((m0 : ℂ) * (Real.log r : ℂ) + (n0 : ℂ) * (2 * Real.pi * Complex.I))).re =
            ((m - m0 : ℤ) : ℝ) * Real.log r := by simp; ring
        rwa [h2] at h1
      have him : |((n - n0 : ℤ) : ℝ) * (2 * Real.pi)| < Real.pi / 2 := by
        have h1 := (Complex.abs_im_le_norm _).trans_lt (lt_of_lt_of_le hv (min_le_right _ _))
        have h2 : (((m : ℂ) * (Real.log r : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)) -
            ((m0 : ℂ) * (Real.log r : ℂ) + (n0 : ℂ) * (2 * Real.pi * Complex.I))).im =
            ((n - n0 : ℤ) : ℝ) * (2 * Real.pi) := by simp; ring
        rwa [h2] at h1
      have hm_eq : m = m0 := by
        by_contra h
        have h1 : (1 : ℝ) ≤ |((m - m0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
        rw [abs_mul, abs_of_neg hlog_neg] at hre
        nlinarith
      have hn_eq : n = n0 := by
        by_contra h
        have h1 : (1 : ℝ) ≤ |((n - n0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
        rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)] at him
        nlinarith [Real.pi_pos]
      subst hm_eq; subst hn_eq; exact hne rfl
    · have hclosed : IsClosed {v : ℂ | ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m} := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro u hu
        rw [mem_compl_iff, mem_setOf_eq] at hu
        have hne : thetaP r (Complex.exp u) ≠ 0 := by
          rw [ne_eq, thetaP_eq_zero_iff hr0 hr1 (Complex.exp_ne_zero u)]; exact hu
        have hcont : Continuous (fun z : ℂ => thetaP r (Complex.exp z)) := by
          unfold thetaP
          exact ((continuous_const.sub Complex.continuous_exp).mul
            ((qPoch_differentiable hr0 hr1).continuous.comp Complex.continuous_exp)).mul
            ((qPoch_differentiable hr0 hr1).continuous.comp
              (Complex.continuous_exp.inv₀ Complex.exp_ne_zero))
        have hopen : IsOpen {z : ℂ | thetaP r (Complex.exp z) ≠ 0} := isOpen_ne.preimage hcont
        rcases Metric.isOpen_iff.mp hopen u hne with ⟨ρ, hρ, hball⟩
        refine ⟨ρ, hρ, fun z hz => ?_⟩
        have hz' : thetaP r (Complex.exp z) ≠ 0 := hball hz
        rw [mem_compl_iff, mem_setOf_eq]
        rwa [← thetaP_eq_zero_iff hr0 hr1 (Complex.exp_ne_zero z)]
      rcases Metric.isOpen_iff.mp hclosed.isOpen_compl v0 hv0 with ⟨ρ, hρ, hball⟩
      exact ⟨ρ, hρ, fun v hv _ => hball hv⟩
  intro v0
  rcases hlat_discrete v0 with ⟨ρ, hρ, hball⟩
  have hdiff_off : DifferentiableOn ℂ (Ffun r) (Metric.ball v0 ρ \ {v0}) := by
    intro v ⟨hv, hne⟩
    have hnot : ¬ ∃ m : ℤ, Complex.exp v = (r : ℂ) ^ m := hball v hv hne
    have hopen_off : IsOpen (Metric.ball v0 ρ \ {v0}) := Metric.isOpen_ball.sdiff isClosed_singleton
    have hEq : ∀ᶠ z in 𝓝 v, Ffun r z = Efun r z - Pfun r z := by
      filter_upwards [hopen_off.mem_nhds ⟨hv, hne⟩] with z ⟨hz, hzne⟩
      unfold Ffun; rw [if_neg (hball z hz hzne)]
    have hd : DifferentiableAt ℂ (fun z => Efun r z - Pfun r z) v :=
      (Efun_differentiableAt hr0 hr1 (by push_neg at hnot; exact hnot)).sub
        (Pfun_differentiableAt hr0 hr1 (by push_neg at hnot; exact hnot))
    exact (hd.congr_of_eventuallyEq hEq).differentiableWithinAt
  by_cases hv0 : ∃ m : ℤ, Complex.exp v0 = (r : ℂ) ^ m
  · rcases (exp_eq_r_zpow_iff hr0 hr1 v0).mp hv0 with ⟨m0, n0, rfl⟩
    have hcont0 : ContinuousAt (Ffun r) 0 := by
      rw [continuousAt_iff_punctured_nhds]
      have hF0 : Ffun r 0 = 0 := by unfold Ffun; rw [if_pos ⟨0, by simp⟩]
      rw [hF0]
      have hlim := Efun_sub_Pfun_tendsto_zero hr0 hr8
      rcases hlat_discrete 0 with ⟨ρ0, hρ0, hball0⟩
      refine hlim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ0),
        self_mem_nhdsWithin] with z hz hzne
      rw [mem_compl_iff, mem_singleton_iff] at hzne
      unfold Ffun
      rw [if_neg (hball0 z hz hzne)]
    let c0 : ℂ := (m0 : ℂ) * (Real.log r : ℂ) + (n0 : ℂ) * (2 * Real.pi * Complex.I)
    have hshift : Ffun r = fun z => Ffun r (z - c0) := by
      ext z
      have h1 := Ffun_add_int_periods hr0 hr1 (z - c0) m0 n0
      have h2 : z - c0 + (m0 : ℂ) * (Real.log r : ℂ) + (n0 : ℂ) * (2 * Real.pi * Complex.I) = z := by
        dsimp only [c0]; ring
      rw [h2] at h1
      exact h1
    have hcont_v0 : ContinuousAt (Ffun r) c0 := by
      rw [hshift]
      have hsub : ContinuousAt (fun z : ℂ => z - c0) c0 := continuousAt_id.sub continuousAt_const
      have hcomp := ContinuousAt.comp (f := fun z : ℂ => z - c0) (g := Ffun r) (by simpa [sub_self] using hcont0) hsub
      exact hcomp
    have hdiffOn := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds c0 hρ)).mp ⟨hdiff_off, hcont_v0⟩
    exact hdiffOn.differentiableAt (Metric.ball_mem_nhds c0 hρ)
  · have hEq : ∀ᶠ z in 𝓝 v0, Ffun r z = Efun r z - Pfun r z := by
      filter_upwards [Metric.ball_mem_nhds v0 hρ] with z hz
      by_cases hzeq : z = v0
      · subst hzeq; unfold Ffun; rw [if_neg hv0]
      · unfold Ffun; rw [if_neg (hball z hz hzeq)]
    have hd : DifferentiableAt ℂ (fun z => Efun r z - Pfun r z) v0 :=
      (Efun_differentiableAt hr0 hr1 (by push_neg at hv0; exact hv0)).sub
        (Pfun_differentiableAt hr0 hr1 (by push_neg at hv0; exact hv0))
    exact hd.congr_of_eventuallyEq hEq

private lemma Ffun_eq_zero {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) (v : ℂ) :
    Ffun r v = 0 := by
  have hr1 : r < 1 := by linarith
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hdiff : Differentiable ℂ (Ffun r) := Ffun_differentiable hr0 hr8
  let K : Set ℂ := {z : ℂ | Real.log r ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi}
  have hK_compact : IsCompact K := by
    have h1 : K = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Set.Icc (Real.log r) 0 ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      ext z
      simp only [K, mem_preimage, mem_prod, mem_Icc, mem_setOf_eq,
        ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
      tauto
    rw [h1]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hK_bdd : Bornology.IsBounded (Ffun r '' K) :=
    (hK_compact.image hdiff.continuous).isBounded
  have hrange_sub : Set.range (Ffun r) ⊆ Ffun r '' K := by
    rintro _ ⟨z, rfl⟩
    let L : ℝ := -Real.log r
    have hLpos : 0 < L := by linarith
    let m : ℤ := ⌈z.re / L⌉
    let n : ℤ := -⌊z.im / (2 * Real.pi)⌋
    let w : ℂ := z + (m : ℂ) * (Real.log r : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I)
    have hwK : w ∈ K := by
      have hwre : w.re = z.re - (⌈z.re / L⌉ : ℝ) * L := by
        simp [w, m, L]
      have hwim : w.im = z.im - (⌊z.im / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        simp [w, n]; ring
      have hceil1 : z.re / L ≤ (⌈z.re / L⌉ : ℝ) := Int.le_ceil _
      have hceil2 : (⌈z.re / L⌉ : ℝ) < z.re / L + 1 := Int.ceil_lt_add_one _
      have hfl1 : (⌊z.im / (2 * Real.pi)⌋ : ℝ) ≤ z.im / (2 * Real.pi) := Int.floor_le _
      have hfl2 : z.im / (2 * Real.pi) < (⌊z.im / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hwre]
        have := mul_lt_mul_of_pos_right hceil2 hLpos
        rw [add_mul, div_mul_cancel₀ _ hLpos.ne', one_mul] at this
        linarith
      · rw [hwre]
        have := mul_le_mul_of_nonneg_right hceil1 hLpos.le
        rw [div_mul_cancel₀ _ hLpos.ne'] at this
        linarith
      · rw [hwim]
        have := mul_le_mul_of_nonneg_right hfl1 h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at this
        linarith
      · rw [hwim]
        have := mul_lt_mul_of_pos_right hfl2 h2pi
        rw [add_mul, div_mul_cancel₀ _ h2pi.ne', one_mul] at this
        linarith
    exact ⟨w, hwK, Ffun_add_int_periods hr0 hr1 z m n⟩
  have hbdd : Bornology.IsBounded (Set.range (Ffun r)) := hK_bdd.subset hrange_sub
  have hconst := hdiff.apply_eq_apply_of_bounded hbdd v 0
  have hF0 : Ffun r 0 = 0 := by unfold Ffun; rw [if_pos ⟨0, by simp⟩]
  rw [hconst, hF0]

/-! ### Part 4: Evaluate at `v = 2πi / 3` to obtain the real-analytic cubic AGM identity -/

private def chi3 (n : ℕ) : ℚ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

private lemma phi_eq_tsum_sq {w : ℂ} (hw : ‖w‖ < 1) :
    phi w = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖w‖ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg (norm_nonneg w)]; exact hw)
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖w‖ ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * ‖w‖ ^ n) 1).mpr h1
    exact Summable.of_norm_bounded h2 fun n => by
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast; exact le_rfl
  have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have hs_tail : ∀ k : ℕ, Summable (fun n : ℕ => ((n + k + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) := by
    intro k
    have hpoly : Summable (fun n : ℕ => ((n + k + 1 : ℝ) ^ 2) * ‖w‖ ^ n) := by
      have h0 := summable_geometric_of_lt_one (norm_nonneg w) hw
      have h1s := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg (norm_nonneg w)]; exact hw)
      have h2s := summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg (norm_nonneg w)]; exact hw)
      refine ((h2s.add (h1s.mul_left (2 * (k + 1 : ℝ)))).add (h0.mul_left ((k + 1 : ℝ) ^ 2))).congr fun n => ?_
      ring
    exact Summable.of_norm_bounded (hpoly.mul_right (‖w‖ ^ 4)) fun n => by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast, pow_add]; push_cast; ring_nf; exact le_rfl
  have hshift1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      w + 4 * w ^ 2 + ∑' n : ℕ, ((n + 3 : ℕ) : ℂ) ^ 2 * w ^ (n + 3) := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    have htail : (∑' n : ℕ, ((n + 1 + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1 + 1 + 1)) =
        ∑' n : ℕ, ((n + 3 : ℕ) : ℂ) ^ 2 * w ^ (n + 3) :=
      tsum_congr fun n => by push_cast; ring
    rw [htail]; push_cast; ring
  have hshift2 : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      w + ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ 2 * w ^ (n + 2) := by
    rw [hsum.tsum_eq_zero_add]
    have htail : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1 + 1)) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ 2 * w ^ (n + 2) :=
      tsum_congr fun n => by push_cast; ring
    rw [htail]; push_cast; ring
  have hA : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      w + 4 * w ^ 2 + 9 * w ^ 3 + ∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4) := by
    rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hsum).tsum_eq_zero_add]
    have htail : (∑' n : ℕ, ((n + 1 + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1 + 2 + 1)) =
        ∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4) :=
      tsum_congr fun n => by push_cast; ring
    rw [htail]; push_cast; ring
  have hB : (-3 * w) * (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      -3 * w ^ 2 - 12 * w ^ 3 + ∑' n : ℕ, (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) := by
    rw [hshift1, mul_add, mul_add, ← tsum_mul_left]
    have htail : (∑' n : ℕ, (-3 * w) * (((n + 3 : ℕ) : ℂ) ^ 2 * w ^ (n + 3))) =
        ∑' n : ℕ, (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) :=
      tsum_congr fun n => by push_cast; rw [show n + 4 = (n + 3) + 1 by omega, pow_succ]; ring
    rw [htail]; ring
  have hC : (3 * w ^ 2) * (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      3 * w ^ 3 + ∑' n : ℕ, (3 : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) := by
    rw [hshift2, mul_add, ← tsum_mul_left]
    have htail : (∑' n : ℕ, (3 * w ^ 2) * (((n + 2 : ℕ) : ℂ) ^ 2 * w ^ (n + 2))) =
        ∑' n : ℕ, (3 : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) :=
      tsum_congr fun n => by push_cast; rw [show n + 4 = (n + 2) + 2 by omega, pow_add]; ring
    rw [htail]; ring
  have hD : (-w ^ 3) * (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) =
      ∑' n : ℕ, (-1 : ℂ) * (((n + 0 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by push_cast; rw [show n + 4 = (n + 1) + 3 by omega, pow_add]; ring
  have sA := hs_tail 3
  have sB := (hs_tail 2).mul_left (-3 : ℂ)
  have sC := (hs_tail 1).mul_left (3 : ℂ)
  have sD := (hs_tail 0).mul_left (-1 : ℂ)
  have sAB : Summable (fun n : ℕ => ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4) +
      (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4))) := sA.add sB
  have sABC : Summable (fun n : ℕ => ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4) +
      (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) +
      (3 : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4))) := sAB.add sC
  have hcomb_zero : (∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) +
      (∑' n : ℕ, (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4))) +
      (∑' n : ℕ, (3 : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4))) +
      (∑' n : ℕ, (-1 : ℂ) * (((n + 0 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4))) = 0 := by
    rw [← sA.tsum_add sB, ← sAB.tsum_add sC, ← sABC.tsum_add sD]
    have hz : ∀ n : ℕ, ((n + 3 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4) +
        (-3 : ℂ) * (((n + 2 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) +
        (3 : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) +
        (-1 : ℂ) * (((n + 0 + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 4)) = 0 := fun n => by push_cast; ring
    simp_rw [hz]; exact tsum_zero
  have hmul : (1 - w) ^ 3 * (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * w ^ (n + 1)) = w * (1 + w) := by
    linear_combination hA + hB + hC + hD + hcomb_zero
  unfold phi
  rw [div_eq_iff (pow_ne_zero 3 h1w)]
  linear_combination hmul.symm

private lemma cubic_agm_analytic {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8) :
    (qPoch r 1) ^ 9 / (qPoch (r ^ 3) 1) ^ 3 =
      1 - 9 * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1)) := by
  have hr1 : r < 1 := by linarith
  have hr3_0 : 0 < r ^ 3 := pow_pos hr0 3
  have hr3_1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  let v0 : ℂ := 2 * Real.pi * Complex.I / 3
  let ω : ℂ := Complex.exp v0
  have hω_norm : ‖ω‖ = 1 := by
    have : v0 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by simp [v0]; ring
    rw [show ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by rw [← this]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω_cube : ω ^ 3 = 1 := by
    dsimp only [ω, v0]
    rw [← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hω_ne_one : ω ≠ 1 := by
    dsimp only [ω, v0]
    intro h
    rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk' : (k : ℂ) = 1 / 3 := by
      have : (k : ℂ) * (2 * Real.pi * Complex.I) = (1 / 3 : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination -hk
      exact mul_right_cancel₀ h2pi this
    have hkR : (k : ℝ) = 1 / 3 := by simpa using congrArg Complex.re hk'
    have hk3 : (3 * k : ℤ) = 1 := by
      have : ((3 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hω_minpoly : ω ^ 2 + ω + 1 = 0 := by
    have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hω_ne_one)
  have hω_inv : ω⁻¹ = ω ^ 2 := by
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    field_simp [hω0]; exact hω_cube.symm
  have hω_neg : Complex.exp (-v0) = ω⁻¹ := Complex.exp_neg v0
  have hω_sq : Complex.exp (2 * v0) = ω ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  have hnot_lat : ¬ ∃ m : ℤ, Complex.exp v0 = (r : ℂ) ^ m := by
    rintro ⟨m, hm⟩
    have hnorm : ‖Complex.exp v0‖ = r ^ m := by
      rw [hm, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [show Complex.exp v0 = ω from rfl, hω_norm] at hnorm
    have hm0 : m = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hgt1 : 1 < r ^ m := by
          have : 1 < (r⁻¹) ^ (-m).toNat := one_lt_pow₀ ((one_lt_inv₀ hr0).mpr hr1) (by omega)
          have heq : (r⁻¹) ^ (-m).toNat = r ^ m := by
            rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
          linarith
        linarith
      · have hlt1 : r ^ m < 1 := by
          have : r ^ m.toNat < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
          rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at this
        linarith
    subst hm0; rw [zpow_zero] at hm; exact hω_ne_one hm
  have hEP : Efun r v0 = Pfun r v0 := by
    have h0 := Ffun_eq_zero hr0 hr8 v0
    unfold Ffun at h0
    rw [if_neg hnot_lat] at h0
    exact sub_eq_zero.mp h0
  have htheta_ω : thetaP r ω * qPoch r 1 = (1 - ω) * qPoch (r ^ 3) 1 := by
    have hlimL := ((tendsto_const_nhds (x := 1 - ω)).mul
      ((qPoch_has_limit hr0 hr1 ω).mul (qPoch_has_limit hr0 hr1 ω⁻¹))).mul (qPoch_has_limit hr0 hr1 1)
    have hlimR := (tendsto_const_nhds (x := 1 - ω)).mul (qPoch_has_limit hr3_0 hr3_1 1)
    have hlimL' : Tendsto (fun N => (1 - ω) *
        (∏ n ∈ Finset.range N, (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + 1) * 1))) atTop
        (𝓝 ((1 - ω) * (qPoch r ω * qPoch r ω⁻¹) * qPoch r 1)) := by
      refine hlimL.congr fun N => ?_
      rw [mul_assoc (1 - ω), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [hω_inv]
      push_cast
      have hpow3 : ((r : ℂ) ^ 3) ^ (n + 1) = ((r : ℂ) ^ (n + 1)) ^ 3 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow3]
      linear_combination (-(r : ℂ) ^ (n + 1) + ((r : ℂ) ^ (n + 1)) ^ 2) * hω_minpoly +
        (((r : ℂ) ^ (n + 1)) ^ 2 - ((r : ℂ) ^ (n + 1)) ^ 3) * hω_cube
    have heq := tendsto_nhds_unique hlimL' hlimR
    unfold thetaP
    rwa [← mul_assoc (1 - ω)] at heq
  have htheta_ω2 : thetaP r (ω ^ 2) = -ω ^ 2 * thetaP r ω := by
    rw [← hω_inv]
    unfold thetaP
    rw [inv_inv, hω_inv]
    linear_combination -qPoch r ω * qPoch r (ω ^ 2) * hω_cube
  have hPval : Pfun r v0 = -(1 - ω)⁻¹ ^ 3 * ((qPoch r 1) ^ 9 / (qPoch (r ^ 3) 1) ^ 3) := by
    unfold Pfun
    change ω * (qPoch r 1) ^ 6 * thetaP r (Complex.exp (2 * v0)) / (thetaP r ω) ^ 4 = _
    rw [hω_sq, htheta_ω2]
    have htne : thetaP r ω ≠ 0 := by
      rw [ne_eq, thetaP_eq_zero_iff hr0 hr1 (Complex.exp_ne_zero v0)]; exact hnot_lat
    have hq1ne : qPoch r 1 ≠ 0 := qPoch_one_ne_zero hr0 hr1
    have hq3ne : qPoch (r ^ 3) 1 ≠ 0 := qPoch_one_ne_zero hr3_0 hr3_1
    have h1ωne : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne_one.symm
    have htheta_eq : thetaP r ω = (1 - ω) * qPoch (r ^ 3) 1 / qPoch r 1 := by
      rw [eq_div_iff hq1ne]; exact htheta_ω
    have hsimp : ω * (qPoch r 1) ^ 6 * (-ω ^ 2 * thetaP r ω) / (thetaP r ω) ^ 4 =
        -((qPoch r 1) ^ 6 / (thetaP r ω) ^ 3) := by
      have hnum : ω * (qPoch r 1) ^ 6 * (-ω ^ 2 * thetaP r ω) = -(qPoch r 1) ^ 6 * thetaP r ω := by
        calc ω * (qPoch r 1) ^ 6 * (-ω ^ 2 * thetaP r ω)
            = -(ω ^ 3) * (qPoch r 1) ^ 6 * thetaP r ω := by ring
          _ = -(qPoch r 1) ^ 6 * thetaP r ω := by rw [hω_cube]; ring
      rw [hnum]
      field_simp [htne]
    rw [hsimp, htheta_eq]
    field_simp [hq1ne, hq3ne, h1ωne]
  have hω_pow_diff : ∀ m : ℕ, ω ^ m - (ω⁻¹) ^ m = (ω - ω ^ 2) * ((chi3 m : ℚ) : ℂ) := by
    intro m
    have hmod : ω ^ m = ω ^ (m % 3) := by
      conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hω_cube, one_pow, one_mul]
    have hmod2 : (ω⁻¹) ^ m = (ω ^ 2) ^ (m % 3) := by
      rw [hω_inv]
      conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, show (ω ^ 2) ^ 3 = 1 by
        rw [← pow_mul, mul_comm, pow_mul, hω_cube, one_pow], one_pow, one_mul]
    rw [hmod, hmod2]
    unfold chi3
    have hlt3 : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    interval_cases (m % 3)
    · simp
    · simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Rat.cast_neg, Rat.cast_one]
      linear_combination -ω * hω_cube
  have hdouble : (∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * ω) - phi ((r : ℂ) ^ (k + 1) * ω⁻¹))) =
      (ω - ω ^ 2) * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1)) := by
    have hterm_k : ∀ k : ℕ, phi ((r : ℂ) ^ (k + 1) * ω) - phi ((r : ℂ) ^ (k + 1) * ω⁻¹) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ ((k + 1) * (n + 1)) * (ω ^ (n + 1) - (ω⁻¹) ^ (n + 1)) := by
      intro k
      have hlt1 : ‖(r : ℂ) ^ (k + 1) * ω‖ < 1 := by
        rw [norm_ofReal_pow_mul hr0.le, hω_norm, mul_one]; exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
      have hlt2 : ‖(r : ℂ) ^ (k + 1) * ω⁻¹‖ < 1 := by
        rw [norm_ofReal_pow_mul hr0.le, norm_inv, hω_norm, inv_one, mul_one]
        exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
      rw [phi_eq_tsum_sq hlt1, phi_eq_tsum_sq hlt2]
      have hsA : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ 2 * ((r : ℂ) ^ (k + 1) * ω) ^ (n + 1)) := by
        have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω‖ ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hlt1)
        have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω‖ ^ (n + 1)) :=
          (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω‖ ^ n) 1).mpr h0
        exact Summable.of_norm_bounded h1 fun n => by
          simp only [norm_mul, norm_pow, Complex.norm_natCast]; exact le_rfl
      have hsB : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ 2 * ((r : ℂ) ^ (k + 1) * ω⁻¹) ^ (n + 1)) := by
        have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω⁻¹‖ ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hlt2)
        have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω⁻¹‖ ^ (n + 1)) :=
          (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * ‖(r : ℂ) ^ (k + 1) * ω⁻¹‖ ^ n) 1).mpr h0
        exact Summable.of_norm_bounded h1 fun n => by
          simp only [norm_mul, norm_pow, Complex.norm_natCast]; exact le_rfl
      rw [← hsA.tsum_sub hsB]
      refine tsum_congr fun n => ?_
      rw [mul_pow, mul_pow, ← pow_mul]; ring
    simp_rw [hterm_k]
    let F : ℕ → ℕ → ℂ := fun k n =>
      ((n + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ ((k + 1) * (n + 1)) *
        (ω ^ (n + 1) - (ω⁻¹) ^ (n + 1))
    have hs_prod : Summable (Function.uncurry F) := by
      have hdom : Summable (fun p : ℕ × ℕ =>
          2 * ((p.2 + 1 : ℝ) ^ 2 * (r ^ p.1 * r ^ (p.2 + 1)))) := by
        have h1 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0.le hr1
        have h20 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
        have h2 : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * r ^ (n + 1)) :=
          ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) 1).mpr h20).congr fun n => by push_cast; ring
        have hp := (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).mul_left 2
        exact hp.congr fun p => by ring
      refine Summable.of_norm_bounded hdom fun p => ?_
      change ‖((p.2 + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) *
        (ω ^ (p.2 + 1) - (ω⁻¹) ^ (p.2 + 1))‖ ≤ _
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hdiff2 : ‖ω ^ (p.2 + 1) - (ω⁻¹) ^ (p.2 + 1)‖ ≤ 2 := by
        calc ‖ω ^ (p.2 + 1) - (ω⁻¹) ^ (p.2 + 1)‖
            ≤ ‖ω ^ (p.2 + 1)‖ + ‖(ω⁻¹) ^ (p.2 + 1)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, norm_pow, norm_inv, hω_norm]; norm_num
      have hpow_le : r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r ^ p.1 * r ^ (p.2 + 1) := by
        rw [← pow_add]; apply pow_le_pow_of_le_one hr0.le hr1.le; nlinarith
      push_cast
      calc (p.2 + 1 : ℝ) ^ 2 * r ^ ((p.1 + 1) * (p.2 + 1)) * ‖ω ^ (p.2 + 1) - (ω⁻¹) ^ (p.2 + 1)‖
          ≤ (p.2 + 1 : ℝ) ^ 2 * (r ^ p.1 * r ^ (p.2 + 1)) * 2 := by gcongr
        _ = 2 * ((p.2 + 1 : ℝ) ^ 2 * (r ^ p.1 * r ^ (p.2 + 1))) := by ring
    change (∑' k : ℕ, ∑' n : ℕ, F k n) = _
    rw [← Summable.tsum_comm hs_prod]
    dsimp only [F]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hω_pow_diff (n + 1)]
    have hgeom : (∑' k : ℕ, (r : ℂ) ^ ((k + 1) * (n + 1))) = (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1)) := by
      have hnorm_rn : ‖(r : ℂ) ^ (n + 1)‖ < 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)
      have hsum_g := tsum_geometric_of_norm_lt_one hnorm_rn
      have hrew : (fun k : ℕ => (r : ℂ) ^ ((k + 1) * (n + 1))) =
          fun k : ℕ => (r : ℂ) ^ (n + 1) * ((r : ℂ) ^ (n + 1)) ^ k := by
        ext k; rw [← pow_mul, ← pow_add, show n + 1 + (n + 1) * k = (k + 1) * (n + 1) by ring]
      rw [hrew, tsum_mul_left, hsum_g, div_eq_mul_inv]
    have hpull : (∑' k : ℕ, ((n + 1 : ℕ) : ℂ) ^ 2 * (r : ℂ) ^ ((k + 1) * (n + 1)) *
        ((ω - ω ^ 2) * ((chi3 (n + 1) : ℚ) : ℂ))) =
        (((n + 1 : ℕ) : ℂ) ^ 2 * ((ω - ω ^ 2) * ((chi3 (n + 1) : ℚ) : ℂ))) *
        ∑' k : ℕ, (r : ℂ) ^ ((k + 1) * (n + 1)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun k => by ring
    rw [hpull, hgeom]; ring
  have h1ωne : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne_one.symm
  have hEval : Efun r v0 = -(1 - ω)⁻¹ ^ 3 *
      (1 - 9 * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) := by
    have hphi_ω : phi ω = -(1 - ω)⁻¹ ^ 3 := by
      unfold phi
      field_simp [h1ωne]
      linear_combination hω_minpoly
    have hcube_1ω : (1 - ω) ^ 3 = -3 * (ω - ω ^ 2) := by
      linear_combination -hω_cube
    have hsq : (ω - ω ^ 2) ^ 2 = -3 := by
      linear_combination (ω - 2) * hω_cube + hω_minpoly
    have hcoeff : ω - ω ^ 2 = 9 * ((1 - ω)⁻¹ ^ 3) := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 3 h1ωne)]
      calc (ω - ω ^ 2) * (1 - ω) ^ 3 = (ω - ω ^ 2) * (-3 * (ω - ω ^ 2)) := by rw [hcube_1ω]
        _ = -3 * (ω - ω ^ 2) ^ 2 := by ring
        _ = -3 * (-3) := by rw [hsq]
        _ = 9 := by norm_num
    unfold Efun
    change phi ω + (∑' k : ℕ, (phi ((r : ℂ) ^ (k + 1) * ω) - phi ((r : ℂ) ^ (k + 1) * Complex.exp (-v0)))) = _
    rw [hω_neg, hphi_ω, hdouble, hcoeff]
    ring
  rw [hEval, hPval] at hEP
  have hfac : -(1 - ω)⁻¹ ^ 3 ≠ 0 := by simp [h1ωne]
  exact (mul_left_cancel₀ hfac hEP).symm

/-! ### Part 5: Extract exact `PowerSeries ℚ` coefficients via `r → 0⁺` -/

private def fDiv (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, chi3 d * (d : ℚ) ^ 2

private lemma poly_eq_zero_of_isBigO_pow {N : ℕ} (c : ℕ → ℝ)
    (hO : ∃ C : ℝ, ∀ r : ℝ, 0 < r → r < 1 / 8 →
      |∑ m ∈ Finset.range (N + 1), c m * r ^ m| ≤ C * r ^ (N + 1)) :
    ∀ m ≤ N, c m = 0 := by
  rcases hO with ⟨C, hC⟩
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hprev : ∀ j ∈ Finset.range m, c j = 0 := fun j hj =>
      ih j (Finset.mem_range.mp hj) (le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hm)
    by_contra hcm
    have hpos_cm : 0 < |c m| := abs_pos.mpr hcm
    let S : ℝ := ∑ j ∈ Finset.Ico (m + 1) (N + 1), |c j|
    let δ : ℝ := min (1 / 16) (|c m| / (2 * (|C| + S + 1)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ8 : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ1 : δ ≤ 1 := by linarith
    have hsum_split : ∑ j ∈ Finset.range (N + 1), c j * δ ^ j =
        c m * δ ^ m + ∑ j ∈ Finset.Ico (m + 1) (N + 1), c j * δ ^ j := by
      have h1 : Finset.range (N + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (N + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega)]
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by rw [hprev j hj, zero_mul]), zero_add]
    have hbound := hC δ hδ0 hδ8
    rw [hsum_split] at hbound
    have htail : |∑ j ∈ Finset.Ico (m + 1) (N + 1), c j * δ ^ j| ≤ S * δ ^ (m + 1) := by
      calc |∑ j ∈ Finset.Ico (m + 1) (N + 1), c j * δ ^ j|
          ≤ ∑ j ∈ Finset.Ico (m + 1) (N + 1), |c j * δ ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico (m + 1) (N + 1), |c j| * δ ^ (m + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0.le j)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1 (Finset.mem_Ico.mp hj).1) (abs_nonneg _)
        _ = S * δ ^ (m + 1) := by rw [← Finset.sum_mul]
    have hcm_bound : |c m| * δ ^ m ≤ (|C| + S) * δ ^ (m + 1) := by
      have htri := abs_sub_abs_le_abs_sub (c m * δ ^ m) (-(∑ j ∈ Finset.Ico (m + 1) (N + 1), c j * δ ^ j))
      simp only [sub_neg_eq_add, abs_neg] at htri
      rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0.le m)] at htri
      have hCN : C * δ ^ (N + 1) ≤ |C| * δ ^ (m + 1) := by
        have h1 : C * δ ^ (N + 1) ≤ |C| * δ ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hδ0.le _)
        have h2 : δ ^ (N + 1) ≤ δ ^ (m + 1) := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
      linarith
    have hdiv : |c m| ≤ (|C| + S) * δ := by
      have hdm : 0 < δ ^ m := pow_pos hδ0 m
      rw [pow_succ, ← mul_assoc] at hcm_bound
      exact le_of_mul_le_mul_right (by linarith) hdm
    have hlt : (|C| + S) * δ < |c m| := by
      have hδle : δ ≤ |c m| / (2 * (|C| + S + 1)) := min_le_right _ _
      have hposD : 0 < 2 * (|C| + S + 1) := by positivity
      have hm1 : (|C| + S) * δ ≤ (|C| + S) * (|c m| / (2 * (|C| + S + 1))) :=
        mul_le_mul_of_nonneg_left hδle (by positivity)
      have hm2 : (|C| + S) * (|c m| / (2 * (|C| + S + 1))) < |c m| := by
        rw [← mul_div_assoc, div_lt_iff₀ hposD]
        nlinarith [abs_nonneg C, show 0 ≤ S from Finset.sum_nonneg fun _ _ => abs_nonneg _]
      linarith
    linarith

private lemma bTrunc_poly_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r < 1 / 8 →
      |(∑ m ∈ Finset.range (N + 1), ((coeff m (bTrunc N 1 ^ 3) : ℚ) : ℝ) * r ^ m) -
        (∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9) / (∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3)| ≤
      C * r ^ (N + 1) := by
  let cP : ℕ → ℚ := fun m => coeff m (bTrunc N 1 ^ 3)
  let D_ps : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, (1 - X ^ (3 * k)) ^ 3
  let Num_ps : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, (1 - X ^ k) ^ 9
  have hmul_ps : bTrunc N 1 ^ 3 * D_ps = Num_ps := by
    unfold bTrunc D_ps Num_ps
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hc_ne : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * k)) ≠ 0 := by
      simp [show 3 * k ≠ 0 by omega]
    rw [mul_pow, mul_assoc, one_mul, show 3 * 1 * k = 3 * k by ring]
    have hinv : ((1 - (X : PowerSeries ℚ) ^ (3 * k))⁻¹) ^ 3 * (1 - X ^ (3 * k)) ^ 3 = 1 := by
      rw [← mul_pow, PowerSeries.inv_mul_cancel _ hc_ne, one_pow]
    rw [hinv, mul_one, ← pow_mul]
  let P_poly : Polynomial ℚ := ∑ m ∈ Finset.range (N + 1), Polynomial.C (cP m) * Polynomial.X ^ m
  let D_poly : Polynomial ℚ := ∏ k ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ (3 * k)) ^ 3
  let Num_poly : Polynomial ℚ := ∏ k ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ k) ^ 9
  have hD_coe : (D_poly : PowerSeries ℚ) = D_ps := by
    dsimp only [D_poly, D_ps]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp [map_prod, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply]
  have hNum_coe : (Num_poly : PowerSeries ℚ) = Num_ps := by
    dsimp only [Num_poly, Num_ps]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp [map_prod, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply]
  have hcoeff_diff : ∀ m ≤ N, (P_poly * D_poly - Num_poly).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_sub, sub_eq_zero]
    rw [← Polynomial.coeff_coe (P_poly * D_poly), ← Polynomial.coeff_coe Num_poly,
      Polynomial.coe_mul, hD_coe, hNum_coe, ← hmul_ps, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_eq : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ N := by omega
    congr 1
    rw [Polynomial.coeff_coe]
    dsimp only [P_poly]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
      show p.1 < N + 1 by omega, ↓reduceIte]
    rfl
  let Q_poly : Polynomial ℚ := P_poly * D_poly - Num_poly
  let C1 : ℝ := ∑ j ∈ Finset.range (Q_poly.natDegree + 1), |(Q_poly.coeff j : ℝ)|
  let cD : ℝ := (7 / 8 : ℝ) ^ (3 * N)
  have hcD_pos : 0 < cD := by positivity
  refine ⟨C1 / cD, fun r hr0 hr8 => ?_⟩
  have hP_eval : (∑ m ∈ Finset.range (N + 1), (cP m : ℝ) * r ^ m) =
      (P_poly.map (algebraMap ℚ ℝ)).eval r := by
    dsimp only [P_poly]; simp [Polynomial.eval_finset_sum]
  have hD_eval : (D_poly.map (algebraMap ℚ ℝ)).eval r = ∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3 := by
    dsimp only [D_poly]; simp
  have hNum_eval : (Num_poly.map (algebraMap ℚ ℝ)).eval r = ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9 := by
    dsimp only [Num_poly]; simp
  have hD_ge : cD ≤ (D_poly.map (algebraMap ℚ ℝ)).eval r := by
    rw [hD_eval]
    have hcard : (Finset.Icc 1 N).card = N := by simp
    calc cD = ∏ _k ∈ Finset.Icc 1 N, ((7 / 8 : ℝ) ^ 3) := by
            dsimp only [cD]; rw [Finset.prod_const, hcard, ← pow_mul, mul_comm]
      _ ≤ ∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3 := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun k hk => ?_)
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hrk : r ^ (3 * k) ≤ 1 / 8 :=
              (pow_le_pow_of_le_one hr0.le (by linarith) (show 1 ≤ 3 * k by omega)).trans (by simpa using hr8.le)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hD_pos : 0 < (D_poly.map (algebraMap ℚ ℝ)).eval r := lt_of_lt_of_le hcD_pos hD_ge
  have hQ_bound : |((Q_poly.map (algebraMap ℚ ℝ)).eval r)| ≤ C1 * r ^ (N + 1) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective Rat.cast_injective]
    calc |∑ j ∈ Finset.range (Q_poly.natDegree + 1), (Q_poly.map (algebraMap ℚ ℝ)).coeff j * r ^ j|
        ≤ ∑ j ∈ Finset.range (Q_poly.natDegree + 1), |(Q_poly.coeff j : ℝ) * r ^ j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          simp [Polynomial.coeff_map]
      _ ≤ ∑ j ∈ Finset.range (Q_poly.natDegree + 1), |(Q_poly.coeff j : ℝ)| * r ^ (N + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ≤ N
          · rw [hcoeff_diff j hj, Rat.cast_zero, zero_mul, abs_zero]; positivity
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le j)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hr0.le (by linarith) (by omega)) (abs_nonneg _)
      _ = C1 * r ^ (N + 1) := by rw [← Finset.sum_mul]
  rw [show (∑ m ∈ Finset.range (N + 1), ((coeff m (bTrunc N 1 ^ 3) : ℚ) : ℝ) * r ^ m) =
      (P_poly.map (algebraMap ℚ ℝ)).eval r from hP_eval, ← hNum_eval, ← hD_eval]
  have hnum : ((P_poly.map (algebraMap ℚ ℝ)).eval r) -
      ((Num_poly.map (algebraMap ℚ ℝ)).eval r) / ((D_poly.map (algebraMap ℚ ℝ)).eval r) =
      ((Q_poly.map (algebraMap ℚ ℝ)).eval r) / ((D_poly.map (algebraMap ℚ ℝ)).eval r) := by
    dsimp only [Q_poly]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_mul]
    field_simp [hD_pos.ne']
  rw [hnum, abs_div, abs_of_pos hD_pos]
  calc |(Q_poly.map (algebraMap ℚ ℝ)).eval r| / (D_poly.map (algebraMap ℚ ℝ)).eval r
      ≤ (C1 * r ^ (N + 1)) / cD := div_le_div₀ (by positivity) hQ_bound hcD_pos hD_ge
    _ = (C1 / cD) * r ^ (N + 1) := by ring

private lemma bTrunc_prod_tail_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r < 1 / 8 →
      ‖(qPoch r 1) ^ 9 / (qPoch (r ^ 3) 1) ^ 3 -
        (((∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9) /
          (∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3) : ℝ) : ℂ)‖ ≤
      C * r ^ (N + 1) := by
  let cD : ℝ := (7 / 8 : ℝ) ^ (3 * N)
  have hcD_pos : 0 < cD := by positivity
  refine ⟨128 / cD, fun r hr0 hr8 => ?_⟩
  have hr1 : r < 1 := by linarith
  have hr3_0 : 0 < r ^ 3 := pow_pos hr0 3
  have hr3_1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hr3_8 : r ^ 3 < 1 / 8 := by nlinarith [pow_nonneg hr0.le 2]
  have hb1 : ∀ n, N ≤ n → r ^ (n + 1) * ‖(1 : ℂ)‖ ≤ 1 / 2 := fun n _ => by
    rw [norm_one, mul_one]
    exact (pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_pos n)).trans (by linarith)
  have hb3 : ∀ n, N ≤ n → (r ^ 3) ^ (n + 1) * ‖(1 : ℂ)‖ ≤ 1 / 2 := fun n _ => by
    rw [norm_one, mul_one]
    exact (pow_le_pow_of_le_one hr3_0.le hr3_1.le (Nat.succ_pos n)).trans (by linarith)
  rw [qPoch_eq_tail hr0 hr1 N hb1, qPoch_eq_tail hr3_0 hr3_1 N hb3]
  let A_fin : ℂ := ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1))
  let B_fin : ℂ := ∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (3 * (n + 1)))
  let S1 : ℂ := ∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + N + 1))
  let S3 : ℂ := ∑' n : ℕ, Complex.log (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + N + 1))
  have hA_eq : A_fin ^ 9 = (((∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9 : ℝ)) : ℂ) := by
    dsimp only [A_fin]
    rw [← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro n _; push_cast; rfl
  have hB_eq : B_fin ^ 3 = (((∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3 : ℝ)) : ℂ) := by
    dsimp only [B_fin]
    rw [← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro n _; push_cast; rfl
  have hrew : ((∏ n ∈ Finset.range N, (1 - (r : ℂ) ^ (n + 1) * 1)) *
        Complex.exp (∑' n : ℕ, Complex.log (1 - (r : ℂ) ^ (n + N + 1) * 1))) ^ 9 /
      ((∏ n ∈ Finset.range N, (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + 1) * 1)) *
        Complex.exp (∑' n : ℕ, Complex.log (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + N + 1) * 1))) ^ 3 =
      (A_fin ^ 9 / B_fin ^ 3) * Complex.exp (9 * S1 - 3 * S3) := by
    simp only [mul_one]
    have hB1 : (∏ n ∈ Finset.range N, (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + 1))) = B_fin := by
      refine Finset.prod_congr rfl fun n _ => by push_cast; rw [← pow_mul]
    rw [hB1, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_sub]
    change (A_fin ^ 9 * Complex.exp (((9 : ℕ) : ℂ) * S1)) /
        (B_fin ^ 3 * Complex.exp (((3 : ℕ) : ℂ) * S3)) =
      (A_fin ^ 9 / B_fin ^ 3) * (Complex.exp (9 * S1) / Complex.exp (3 * S3))
    norm_num
    ring
  rw [hrew, hA_eq, hB_eq, ← Complex.ofReal_div]
  set ratio : ℝ := (∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9) / (∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3)
  rw [show (ratio : ℂ) * Complex.exp (9 * S1 - 3 * S3) - (ratio : ℂ) =
      (ratio : ℂ) * (Complex.exp (9 * S1 - 3 * S3) - 1) by ring, norm_mul, Complex.norm_real]
  have hD_ge : cD ≤ ∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3 := by
    have hcard : (Finset.Icc 1 N).card = N := by simp
    calc cD = ∏ _k ∈ Finset.Icc 1 N, ((7 / 8 : ℝ) ^ 3) := by
            dsimp only [cD]; rw [Finset.prod_const, hcard, ← pow_mul, mul_comm]
      _ ≤ ∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3 := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun k hk => ?_)
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hrk : r ^ (3 * k) ≤ 1 / 8 :=
              (pow_le_pow_of_le_one hr0.le hr1.le (show 1 ≤ 3 * k by omega)).trans (by simpa using hr8.le)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hNum_le : |∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => by have : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le; positivity)]
    exact Finset.prod_le_one (fun k _ => by have : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le; positivity)
      (fun k _ => pow_le_one₀ (by have : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le; linarith)
        (by linarith [pow_nonneg hr0.le k]))
  have hratio_le : ‖ratio‖ ≤ 1 / cD := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hcD_pos hD_ge)]
    exact div_le_div₀ (by norm_num) hNum_le hcD_pos hD_ge
  have hS1_le : ‖S1‖ ≤ 3 * r ^ (N + 1) := by
    have hg : Summable (fun n : ℕ => 2 * r ^ (n + N + 1)) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left (2 * r ^ (N + 1))).congr fun n => by
        rw [show n + N + 1 = (N + 1) + n by omega, pow_add]; ring
    have hble : ∀ n : ℕ, ‖Complex.log (1 - (r : ℂ) ^ (n + N + 1))‖ ≤ 2 * r ^ (n + N + 1) := fun n => by
      have h1 : ‖(r : ℂ) ^ (n + N + 1)‖ ≤ 1 / 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_pos _)).trans (by linarith)
      have h2 := norm_log_one_sub_le h1
      rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h2
    have hsum_g : (∑' n : ℕ, 2 * r ^ (n + N + 1)) = 2 * r ^ (N + 1) / (1 - r) := by
      have hrew' : (fun n : ℕ => 2 * r ^ (n + N + 1)) = fun n : ℕ => (2 * r ^ (N + 1)) * r ^ n := by
        ext n; rw [show n + N + 1 = (N + 1) + n by omega, pow_add]; ring
      rw [hrew', tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
    calc ‖S1‖ ≤ ∑' n : ℕ, ‖Complex.log (1 - (r : ℂ) ^ (n + N + 1))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hble hg)
      _ ≤ ∑' n : ℕ, 2 * r ^ (n + N + 1) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hble hg).tsum_le_tsum hble hg
      _ = 2 * r ^ (N + 1) / (1 - r) := hsum_g
      _ ≤ 3 * r ^ (N + 1) := by rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr0.le (N + 1)]
  have hS3_le : ‖S3‖ ≤ 3 * r ^ (N + 1) := by
    have hg : Summable (fun n : ℕ => 2 * (r ^ 3) ^ (n + N + 1)) :=
      ((summable_geometric_of_lt_one hr3_0.le hr3_1).mul_left (2 * (r ^ 3) ^ (N + 1))).congr fun n => by
        rw [show n + N + 1 = (N + 1) + n by omega, pow_add]; ring
    have hble : ∀ n : ℕ, ‖Complex.log (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + N + 1))‖ ≤ 2 * (r ^ 3) ^ (n + N + 1) := fun n => by
      have h1 : ‖((r ^ 3 : ℝ) : ℂ) ^ (n + N + 1)‖ ≤ 1 / 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_0.le]
        exact (pow_le_pow_of_le_one hr3_0.le hr3_1.le (Nat.succ_pos _)).trans (by linarith)
      have h2 := norm_log_one_sub_le h1
      rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_0.le] at h2
    have hsum_g : (∑' n : ℕ, 2 * (r ^ 3) ^ (n + N + 1)) = 2 * (r ^ 3) ^ (N + 1) / (1 - r ^ 3) := by
      have hrew' : (fun n : ℕ => 2 * (r ^ 3) ^ (n + N + 1)) =
          fun n : ℕ => (2 * (r ^ 3) ^ (N + 1)) * (r ^ 3) ^ n := by
        ext n; rw [show n + N + 1 = (N + 1) + n by omega, pow_add]; ring
      rw [hrew', tsum_mul_left, tsum_geometric_of_lt_one hr3_0.le hr3_1, div_eq_mul_inv]
    have hr3_le : (r ^ 3) ^ (N + 1) ≤ r ^ (N + 1) :=
      pow_le_pow_left₀ hr3_0.le (by nlinarith [pow_nonneg hr0.le 2]) (N + 1)
    calc ‖S3‖ ≤ ∑' n : ℕ, ‖Complex.log (1 - ((r ^ 3 : ℝ) : ℂ) ^ (n + N + 1))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hble hg)
      _ ≤ ∑' n : ℕ, 2 * (r ^ 3) ^ (n + N + 1) :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hble hg).tsum_le_tsum hble hg
      _ = 2 * (r ^ 3) ^ (N + 1) / (1 - r ^ 3) := hsum_g
      _ ≤ 3 * r ^ (N + 1) := by rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr0.le (N + 1)]
  have hW_le : ‖9 * S1 - 3 * S3‖ ≤ 36 * r ^ (N + 1) := by
    calc ‖9 * S1 - 3 * S3‖ ≤ ‖9 * S1‖ + ‖3 * S3‖ := norm_sub_le _ _
      _ = 9 * ‖S1‖ + 3 * ‖S3‖ := by rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ 36 * r ^ (N + 1) := by linarith
  have hW_le1 : ‖9 * S1 - 3 * S3‖ ≤ 1 := by
    have hrN : r ^ (N + 1) ≤ (1 / 8 : ℝ) ^ 2 :=
      (pow_le_pow_of_le_one hr0.le hr1.le (show 2 ≤ N + 1 by omega)).trans (pow_le_pow_left₀ hr0.le hr8.le 2)
    linarith
  have hexp_W : ‖Complex.exp (9 * S1 - 3 * S3) - 1‖ ≤ 128 * r ^ (N + 1) := by
    have h1 := norm_exp_sub_one_le_mul_exp (9 * S1 - 3 * S3)
    have h2 : Real.exp ‖9 * S1 - 3 * S3‖ ≤ 3 :=
      (Real.exp_le_exp.mpr hW_le1).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith [norm_nonneg (9 * S1 - 3 * S3)]
  calc ‖ratio‖ * ‖Complex.exp (9 * S1 - 3 * S3) - 1‖
      ≤ (1 / cD) * (128 * r ^ (N + 1)) := mul_le_mul hratio_le hexp_W (norm_nonneg _) (by positivity)
    _ = (128 / cD) * r ^ (N + 1) := by ring

private lemma lambert_tail_bound (N : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r < 1 / 8 →
      ‖(1 - 9 * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
          (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) -
        (∑ m ∈ Finset.range (N + 1), (((if m = 0 then (1 : ℚ) else -9 * fDiv m : ℚ) : ℝ) : ℂ) * (r : ℂ) ^ m)‖ ≤
      C * r ^ (N + 1) := by
  let C_lam : ℝ := 9 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * 2) +
      9 * (2 * ∑' n : ℕ, ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n))
  refine ⟨C_lam, fun r hr0 hr8 => ?_⟩
  have hr1 : r < 1 := by linarith
  have hs_lam : Summable (fun n : ℕ => ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
      (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
    have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) 1).mpr h0
    have hg : Summable (fun n : ℕ => 2 * ((n + 1 : ℝ) ^ 2 * r ^ (n + 1))) :=
      (h1.mul_left 2).congr fun n => by push_cast; ring
    refine Summable.of_norm_bounded hg fun n => ?_
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hchi : ‖((chi3 (n + 1) : ℚ) : ℂ)‖ ≤ 1 := by unfold chi3; split_ifs <;> simp
    have hden : (1 : ℝ) / 2 ≤ ‖1 - (r : ℂ) ^ (n + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ (n + 1))
      rw [norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
      have : r ^ (n + 1) ≤ 1 / 8 := (pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_pos n)).trans (by simpa using hr8.le)
      linarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have hm1 : ‖((chi3 (n + 1) : ℚ) : ℂ)‖ * (n + 1 : ℝ) ^ 2 * r ^ (n + 1) ≤
        1 * (n + 1 : ℝ) ^ 2 * r ^ (n + 1) := by gcongr
    have hnn : 0 ≤ (n + 1 : ℝ) ^ 2 * r ^ (n + 1) := by positivity
    have hstep : 1 * (n + 1 : ℝ) ^ 2 * r ^ (n + 1) ≤
        2 * ((n + 1 : ℝ) ^ 2 * r ^ (n + 1)) * ‖1 - (r : ℂ) ^ (n + 1)‖ := by nlinarith
    exact hm1.trans hstep
  rw [← hs_lam.sum_add_tsum_nat_add N]
  have hfin_cR : (∑ m ∈ Finset.range (N + 1), (((if m = 0 then (1 : ℚ) else -9 * fDiv m : ℚ) : ℝ) : ℂ) * (r : ℂ) ^ m) =
      1 - 9 * ∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
        ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Rat.cast_one, Complex.ofReal_one, pow_zero, mul_one,
      Nat.succ_ne_zero, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [add_comm, sub_eq_add_neg]
    congr 1
    have hsum_neg : (∑ m ∈ Finset.range N, -9 * ((fDiv (m + 1) : ℝ) : ℂ) * (r : ℂ) ^ (m + 1)) =
        -(9 * ∑ m ∈ Finset.Icc 1 N, ((fDiv m : ℝ) : ℂ) * (r : ℂ) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      have h1 : (∑ m ∈ Finset.range N, -9 * ((fDiv (m + 1) : ℝ) : ℂ) * (r : ℂ) ^ (m + 1)) =
          ∑ m ∈ Finset.range N, -(9 * (((fDiv (m + 1) : ℝ) : ℂ) * (r : ℂ) ^ (m + 1))) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; exact Nat.succ.inj h
      · intro m hm; rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro m _; rfl
    rw [hsum_neg]; congr 2
    simp only [fDiv, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hm1, hmN⟩, ⟨hkm, _⟩⟩
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkm (by omega)
      have hkN : k ≤ N := le_trans (Nat.le_of_dvd (by omega) hkm) hmN
      exact ⟨⟨hk0, hkN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkm) hk0, Nat.div_le_div_right hmN⟩⟩
    · rintro ⟨m1, k1⟩ h1 ⟨m2, k2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hm : m1 = m2 := by rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hdiv]
      subst hm; rfl
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hj1, hjN⟩⟩
      refine ⟨⟨k * j, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hkjN : k * j ≤ N := (Nat.mul_le_mul_left k hjN).trans (Nat.mul_div_le N k)
        exact ⟨⟨by nlinarith, hkjN⟩, ⟨dvd_mul_right k j, by nlinarith⟩⟩
      · simp [Nat.mul_div_cancel_left j (by omega : 0 < k)]
    · rintro ⟨m, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      simp only [Nat.mul_div_cancel' hp.2.1, Complex.ofReal_ratCast]
  rw [hfin_cR]
  have hfin_shift : (∑ n ∈ Finset.range N, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
      (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) =
      ∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
        ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k)) := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro n _; ring
  rw [hfin_shift]
  have hrew_diff : (1 - 9 * ((∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
        ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k))) +
        ∑' n : ℕ, ((chi3 (n + N + 1) : ℚ) : ℂ) * ((n + N + 1 : ℕ) : ℂ) ^ 2 *
          (r : ℂ) ^ (n + N + 1) / (1 - (r : ℂ) ^ (n + N + 1)))) -
      (1 - 9 * ∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
        ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j)) =
      -9 * (∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
          ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k) - ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j))) -
      9 * ∑' n : ℕ, ((chi3 (n + N + 1) : ℚ) : ℂ) * ((n + N + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + N + 1) / (1 - (r : ℂ) ^ (n + N + 1)) := by
    have hsub : (∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
          ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k) - ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j))) =
        (∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 * ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k))) -
        (∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub]; ring
  rw [hrew_diff]
  have hp1 : ‖-9 * (∑ k ∈ Finset.Icc 1 N, ((chi3 k : ℚ) : ℂ) * (k : ℂ) ^ 2 *
        ((r : ℂ) ^ k / (1 - (r : ℂ) ^ k) - ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j)))‖ ≤
      9 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * 2) * r ^ (N + 1) := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)) (by norm_num)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hgeom_rem : (r : ℂ) ^ k / (1 - (r : ℂ) ^ k) - ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j) =
        (r : ℂ) ^ (k * (N / k + 1)) / (1 - (r : ℂ) ^ k) := by
      have h1rk : 1 - (r : ℂ) ^ k ≠ 0 := one_sub_ne_zero_of_norm_lt_one (by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact pow_lt_one₀ hr0.le hr1 (by omega))
      rw [sub_eq_iff_eq_add, div_eq_iff h1rk, add_mul, div_mul_cancel₀ _ h1rk]
      have hsum_tel : (∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j)) * (1 - (r : ℂ) ^ k) =
          (r : ℂ) ^ k - (r : ℂ) ^ (k * (N / k + 1)) := by
        have hbij : ∑ j ∈ Finset.Icc 1 (N / k), (r : ℂ) ^ (k * j) =
            (r : ℂ) ^ k * ∑ j ∈ Finset.range (N / k), ((r : ℂ) ^ k) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
          · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro j hj; rw [Finset.mem_Icc] at hj
            rw [← pow_mul, ← pow_add]; congr 1
            have : k + k * (j - 1) = k * j := by
              calc k + k * (j - 1) = k * 1 + k * (j - 1) := by ring
                _ = k * (1 + (j - 1)) := by rw [← mul_add]
                _ = k * j := by congr 1; omega
            exact this.symm
        rw [hbij, mul_assoc, geom_sum_mul_neg, mul_sub, mul_one, ← pow_mul, ← pow_add]
        congr 1; ring_nf
      linear_combination -hsum_tel
    rw [hgeom_rem, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hchi : ‖((chi3 k : ℚ) : ℂ)‖ ≤ 1 := by unfold chi3; split_ifs <;> simp
    have hden : (1 : ℝ) / 2 ≤ ‖1 - (r : ℂ) ^ k‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ k)
      rw [norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
      have : r ^ k ≤ 1 / 8 := (pow_le_pow_of_le_one hr0.le hr1.le hk1).trans (by simpa using hr8.le)
      linarith
    have hpow_ge : N + 1 ≤ k * (N / k + 1) := by have := Nat.lt_mul_div_succ N (by omega : 0 < k); omega
    have hr_le : r ^ (k * (N / k + 1)) ≤ r ^ (N + 1) := pow_le_pow_of_le_one hr0.le hr1.le hpow_ge
    have hdiv : r ^ (k * (N / k + 1)) / ‖1 - (r : ℂ) ^ k‖ ≤ 2 * r ^ (N + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hr0.le (N + 1)]
    calc ‖((chi3 k : ℚ) : ℂ)‖ * (k : ℝ) ^ 2 * (r ^ (k * (N / k + 1)) / ‖1 - (r : ℂ) ^ k‖)
        ≤ 1 * (k : ℝ) ^ 2 * (2 * r ^ (N + 1)) := by gcongr
      _ = (k : ℝ) ^ 2 * 2 * r ^ (N + 1) := by ring
  have hp2 : ‖9 * ∑' n : ℕ, ((chi3 (n + N + 1) : ℚ) : ℂ) * ((n + N + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + N + 1) / (1 - (r : ℂ) ^ (n + N + 1))‖ ≤
      9 * (2 * ∑' n : ℕ, ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n)) * r ^ (N + 1) := by
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsum_d : Summable (fun n : ℕ => ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n)) := by
      have h0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)
      have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 8 : ℝ)‖ < 1)
      refine ((h2.add (h1.mul_left (2 * (N + 1 : ℝ)))).add (h0.mul_left ((N + 1 : ℝ) ^ 2))).congr fun n => ?_
      ring
    have hble : ∀ n : ℕ, ‖((chi3 (n + N + 1) : ℚ) : ℂ) * ((n + N + 1 : ℕ) : ℂ) ^ 2 *
        (r : ℂ) ^ (n + N + 1) / (1 - (r : ℂ) ^ (n + N + 1))‖ ≤
        (2 * r ^ (N + 1)) * ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) := fun n => by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hchi : ‖((chi3 (n + N + 1) : ℚ) : ℂ)‖ ≤ 1 := by unfold chi3; split_ifs <;> simp
      have hden : (1 : ℝ) / 2 ≤ ‖1 - (r : ℂ) ^ (n + N + 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ (n + N + 1))
        rw [norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
        have : r ^ (n + N + 1) ≤ 1 / 8 := (pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_pos _)).trans (by simpa using hr8.le)
        linarith
      have hr_split : r ^ (n + N + 1) ≤ r ^ (N + 1) * (1 / 8 : ℝ) ^ n := by
        rw [show n + N + 1 = (N + 1) + n by omega, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr8.le n) (pow_nonneg hr0.le _)
      rw [div_le_iff₀ (by linarith)]
      push_cast
      have hm1 : ‖((chi3 (n + N + 1) : ℚ) : ℂ)‖ * (n + N + 1 : ℝ) ^ 2 * r ^ (n + N + 1) ≤
          1 * (n + N + 1 : ℝ) ^ 2 * (r ^ (N + 1) * (1 / 8 : ℝ) ^ n) := by gcongr
      have hnn : 0 ≤ r ^ (N + 1) * ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) := by positivity
      have hstep : 1 * (n + N + 1 : ℝ) ^ 2 * (r ^ (N + 1) * (1 / 8 : ℝ) ^ n) ≤
          (2 * r ^ (N + 1)) * ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) * ‖1 - (r : ℂ) ^ (n + N + 1)‖ := by
        nlinarith
      exact hm1.trans hstep
    have hsr := hsum_d.mul_left (2 * r ^ (N + 1))
    have hs_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hble hsr
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs_n
      _ ≤ ∑' n : ℕ, (2 * r ^ (N + 1)) * ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) :=
          hs_n.tsum_le_tsum hble hsr
      _ = (2 * r ^ (N + 1)) * ∑' n : ℕ, ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n) := tsum_mul_left
      _ = 2 * (∑' n : ℕ, ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n)) * r ^ (N + 1) := by ring
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ 9 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * 2) * r ^ (N + 1) +
        9 * (2 * ∑' n : ℕ, ((n + N + 1 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ n)) * r ^ (N + 1) :=
        add_le_add hp1 hp2
    _ = C_lam * r ^ (N + 1) := by dsimp only [C_lam]; ring

private lemma coeff_bTrunc_cube (N : ℕ) (hN : 1 ≤ N) :
    coeff N (bTrunc N 1 ^ 3) = -9 * fDiv N := by
  let cP : ℕ → ℚ := fun m => coeff m (bTrunc N 1 ^ 3)
  let cR : ℕ → ℚ := fun m => if m = 0 then 1 else -9 * fDiv m
  rcases bTrunc_poly_bound N hN with ⟨C1, hC1⟩
  rcases bTrunc_prod_tail_bound N hN with ⟨C2, hC2⟩
  rcases lambert_tail_bound N with ⟨C3, hC3⟩
  have hc_eq : ∀ m ≤ N, (cP m : ℝ) - (cR m : ℝ) = 0 := by
    apply poly_eq_zero_of_isBigO_pow
    refine ⟨C1 + C2 + C3, fun r hr0 hr8 => ?_⟩
    have hEq := cubic_agm_analytic hr0 hr8
    have hA := hC1 r hr0 hr8
    have hB := hC2 r hr0 hr8
    have hC := hC3 r hr0 hr8
    set ratio : ℝ := (∏ k ∈ Finset.Icc 1 N, (1 - r ^ k) ^ 9) /
        (∏ k ∈ Finset.Icc 1 N, (1 - r ^ (3 * k)) ^ 3)
    have hsplit : (((∑ m ∈ Finset.range (N + 1), ((cP m : ℝ) - (cR m : ℝ)) * r ^ m : ℝ) : ℂ)) =
        ((((∑ m ∈ Finset.range (N + 1), (cP m : ℝ) * r ^ m) - ratio : ℝ) : ℂ)) -
        ((qPoch r 1) ^ 9 / (qPoch (r ^ 3) 1) ^ 3 - (ratio : ℂ)) +
        ((1 - 9 * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
            (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) -
          (∑ m ∈ Finset.range (N + 1), ((cR m : ℝ) : ℂ) * (r : ℂ) ^ m)) := by
      rw [← hEq]
      simp only [sub_mul, Finset.sum_sub_distrib, Complex.ofReal_sub,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have htri : ‖(((∑ m ∈ Finset.range (N + 1), ((cP m : ℝ) - (cR m : ℝ)) * r ^ m : ℝ) : ℂ))‖ ≤
        (C1 + C2 + C3) * r ^ (N + 1) := by
      rw [hsplit]
      calc ‖_ - _ + _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ‖((((∑ m ∈ Finset.range (N + 1), (cP m : ℝ) * r ^ m) - ratio : ℝ) : ℂ))‖ +
            ‖(qPoch r 1) ^ 9 / (qPoch (r ^ 3) 1) ^ 3 - (ratio : ℂ)‖ +
            ‖(1 - 9 * ∑' n : ℕ, ((chi3 (n + 1) : ℚ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 *
              (r : ℂ) ^ (n + 1) / (1 - (r : ℂ) ^ (n + 1))) -
              (∑ m ∈ Finset.range (N + 1), ((cR m : ℝ) : ℂ) * (r : ℂ) ^ m)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ C1 * r ^ (N + 1) + C2 * r ^ (N + 1) + C3 * r ^ (N + 1) := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        _ = (C1 + C2 + C3) * r ^ (N + 1) := by ring
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    exact htri
  have hN_eq := hc_eq N le_rfl
  dsimp only [cP, cR] at hN_eq
  rw [if_neg (by omega : N ≠ 0)] at hN_eq
  have : ((coeff N (bTrunc N 1 ^ 3) : ℚ) : ℝ) = ((-9 * fDiv N : ℚ) : ℝ) := by
    push_cast at hN_eq ⊢; linarith
  exact Rat.cast_injective this

/-! ### Part 6: Elementary arithmetic deduction of all 5 clauses of `OMA.S_oeis_a181905.main` -/

private lemma coeff_bTrunc_mono {N M d m : ℕ} (hd : 1 ≤ d) (hMN : M ≤ N) (hmM : m ≤ M) :
    coeff m (bTrunc N d ^ 3) = coeff m (bTrunc M d ^ 3) := by
  have hsplit : bTrunc N d = bTrunc M d *
      ∏ k ∈ Finset.Icc (M + 1) N, (1 - X ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹ := by
    unfold bTrunc
    have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.prod_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega)]
  have hmul_id : ∀ f g : PowerSeries ℚ, constantCoeff g = 1 →
      (∀ j, 1 ≤ j → j ≤ M → coeff j g = 0) → ∀ j ≤ M, coeff j (f * g) = coeff j f := by
    intro f g hg0 hgj j hj
    rw [PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (j, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb0 : 1 ≤ b := by
        by_contra hb; push_neg at hb
        have : b = 0 := by omega
        subst this; exact hne (by ext <;> simp; omega)
      rw [hgj b hb0 (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero j)) hnot
  have hprod_id : ∀ s : Finset ℕ, (∀ k ∈ s, M + 1 ≤ k) →
      constantCoeff (∏ k ∈ s, ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹)) = 1 ∧
      ∀ j, 1 ≤ j → j ≤ M →
        coeff j (∏ k ∈ s, ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹)) = 0 := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨by simp, fun j hj _ => by rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (by omega)]⟩
    | cons k s hks ih =>
      have hk : M + 1 ≤ k := hs k (Finset.mem_cons_self k s)
      rcases ih (fun x hx => hs x (Finset.mem_cons_of_mem hx)) with ⟨ih0, ihj⟩
      rw [Finset.prod_cons]
      have hfac0 : constantCoeff ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹) = 1 := by
        have h1 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (d * k)) = 1 := by
          simp [show d * k ≠ 0 by nlinarith]
        have h2 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * d * k)) = 1 := by
          simp [show 3 * d * k ≠ 0 by nlinarith]
        simp [h1, h2]
      have hfacj : ∀ j, 1 ≤ j → j ≤ M →
          coeff j ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹) = 0 := by
        intro j hj1 hjM
        have hsub1 : ∀ t, 1 ≤ t → t ≤ M → coeff t (1 - (X : PowerSeries ℚ) ^ (d * k)) = 0 := by
          intro t ht1 htM
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            if_neg (by omega), if_neg (by nlinarith), sub_self]
        have hsub3 : ∀ t, 1 ≤ t → t ≤ M → coeff t (1 - (X : PowerSeries ℚ) ^ (3 * d * k)) = 0 := by
          intro t ht1 htM
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            if_neg (by omega), if_neg (by nlinarith), sub_self]
        have hcube : ∀ t, 1 ≤ t → t ≤ M → coeff t ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3) = 0 := by
          intro t ht1 htM
          have hc1 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (d * k)) = 1 := by
            simp [show d * k ≠ 0 by nlinarith]
          have hsq : ∀ u, 1 ≤ u → u ≤ M → coeff u ((1 - (X : PowerSeries ℚ) ^ (d * k)) * (1 - X ^ (d * k))) = 0 := by
            intro u hu1 huM
            rw [hmul_id _ _ hc1 hsub1 u huM]; exact hsub1 u hu1 huM
          rw [show (1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 =
            ((1 - X ^ (d * k)) * (1 - X ^ (d * k))) * (1 - X ^ (d * k)) by ring]
          rw [hmul_id _ _ hc1 hsub1 t htM]; exact hsq t ht1 htM
        have hinv0 : constantCoeff ((1 - (X : PowerSeries ℚ) ^ (3 * d * k))⁻¹) = 1 := by
          simp [show 3 * d * k ≠ 0 by nlinarith]
        have hinvj : ∀ t, 1 ≤ t → t ≤ M → coeff t ((1 - (X : PowerSeries ℚ) ^ (3 * d * k))⁻¹) = 0 := by
          intro t ht1 htM
          have hc_ne : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * d * k)) ≠ 0 := by
            simp [show 3 * d * k ≠ 0 by nlinarith]
          have hmul1 : coeff t ((1 - (X : PowerSeries ℚ) ^ (3 * d * k))⁻¹ * (1 - X ^ (3 * d * k))) = 0 := by
            rw [PowerSeries.inv_mul_cancel _ hc_ne, PowerSeries.coeff_one, if_neg (by omega)]
          have h0_3 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * d * k)) = 1 := by
            simp [show 3 * d * k ≠ 0 by nlinarith]
          rw [hmul_id _ _ h0_3 hsub3 t htM] at hmul1
          exact hmul1
        rw [hmul_id _ _ hinv0 hinvj j hjM]; exact hcube j hj1 hjM
      refine ⟨by simp [hfac0, ih0], fun j hj1 hjM => ?_⟩
      rw [hmul_id _ _ ih0 ihj j hjM]; exact hfacj j hj1 hjM
  rcases hprod_id (Finset.Icc (M + 1) N) (fun k hk => (Finset.mem_Icc.mp hk).1) with ⟨ht0, htj⟩
  rw [hsplit, mul_pow]
  have ht3_0 : constantCoeff ((∏ k ∈ Finset.Icc (M + 1) N,
      ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹)) ^ 3) = 1 := by
    simp [ht0]
  have ht3_j : ∀ j, 1 ≤ j → j ≤ M → coeff j ((∏ k ∈ Finset.Icc (M + 1) N,
      ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹)) ^ 3) = 0 := by
    intro j hj1 hjM
    have hsq : ∀ u, 1 ≤ u → u ≤ M → coeff u ((∏ k ∈ Finset.Icc (M + 1) N,
        ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹)) *
        (∏ k ∈ Finset.Icc (M + 1) N,
          ((1 - (X : PowerSeries ℚ) ^ (d * k)) ^ 3 * (1 - X ^ (3 * d * k))⁻¹))) = 0 := by
      intro u hu1 huM; rw [hmul_id _ _ ht0 htj u huM]; exact htj u hu1 huM
    rw [pow_succ, hmul_id _ _ ht0 htj j hjM, sq]; exact hsq j hj1 hjM
  exact hmul_id _ _ ht3_0 ht3_j m hmM

private lemma coeff_bTrunc_3 (n : ℕ) :
    coeff n (bTrunc n 3 ^ 3) = if 3 ∣ n then coeff (n / 3) (bTrunc n 1 ^ 3) else 0 := by
  let scale3 : PowerSeries ℚ →+* PowerSeries ℚ :=
    { toFun := fun f => PowerSeries.mk fun m => if 3 ∣ m then coeff (m / 3) f else 0
      map_one' := by
        ext m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        by_cases hm : m = 0
        · subst hm; simp
        · rw [if_neg hm]
          split_ifs with h3 hdiv
          · rcases h3 with ⟨q, rfl⟩
            rw [Nat.mul_div_cancel_left _ (by norm_num)] at hdiv
            omega
          · rfl
          · rfl
      map_mul' := fun f g => by
        ext m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
        by_cases hm : 3 ∣ m
        · rw [if_pos hm]
          rcases hm with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q (by norm_num)]
          symm
          rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => 3 ∣ p.1 ∧ 3 ∣ p.2)]
          · refine Finset.sum_nbij (fun p => (p.1 / 3, p.2 / 3)) ?_ ?_ ?_ ?_
            · rintro ⟨a, b⟩ hp
              simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
              rcases hp with ⟨hab, ⟨qa, rfl⟩, ⟨qb, rfl⟩⟩
              rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
              omega
            · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
              simp only [Prod.mk.injEq] at heq
              rcases h1.2 with ⟨⟨qa1, rfl⟩, ⟨qb1, rfl⟩⟩
              rcases h2.2 with ⟨⟨qa2, rfl⟩, ⟨qb2, rfl⟩⟩
              rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num),
                Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at heq
              rcases heq with ⟨rfl, rfl⟩; rfl
            · rintro ⟨qa, qb⟩ hq
              simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq
              refine ⟨(3 * qa, 3 * qb), ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
                exact ⟨by omega, ⟨dvd_mul_right 3 qa, dvd_mul_right 3 qb⟩⟩
              · simp only [Prod.mk.injEq]
                exact ⟨Nat.mul_div_cancel_left qa (by norm_num), Nat.mul_div_cancel_left qb (by norm_num)⟩
            · rintro ⟨a, b⟩ hp
              simp only [Finset.mem_filter] at hp
              simp only [if_pos hp.2.1, if_pos hp.2.2]
          · rintro ⟨a, b⟩ hab hne
            have hab' : a + b = 3 * q := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_contra hnot
            apply hne
            by_cases h1 : 3 ∣ a
            · have h2 : ¬ 3 ∣ b := fun h2 => hnot ⟨h1, h2⟩
              simp [if_neg h2]
            · simp [if_neg h1]
        · rw [if_neg hm]
          symm
          refine Finset.sum_eq_zero fun p hp => ?_
          have hab : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : 3 ∣ p.1
          · have h2 : ¬ 3 ∣ p.2 := fun h2 => hm (hab ▸ dvd_add h1 h2)
            simp [if_neg h2]
          · simp [if_neg h1]
      map_zero' := by ext m; simp
      map_add' := fun f g => by ext m; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp }
  have hscale_X_pow : ∀ k : ℕ, scale3 (X ^ k) = X ^ (3 * k) := by
    intro k
    ext m
    simp only [scale3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    by_cases h1 : 3 ∣ m
    · rw [if_pos h1]
      rcases h1 with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (by norm_num)]
      by_cases h2 : q = k
      · subst h2; simp
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg (fun h : m = 3 * k => h1 (h ▸ dvd_mul_right 3 k))]
  have hscale_bTrunc : scale3 (bTrunc n 1 ^ 3) = bTrunc n 3 ^ 3 := by
    rw [map_pow]
    congr 1
    unfold bTrunc
    rw [map_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hc1 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * 1 * k)) ≠ 0 := by
      simp [show 3 * 1 * k ≠ 0 by omega]
    have hc3 : constantCoeff (1 - (X : PowerSeries ℚ) ^ (3 * 3 * k)) ≠ 0 := by
      simp [show 3 * 3 * k ≠ 0 by omega]
    have hinv_map : scale3 ((1 - X ^ (3 * 1 * k))⁻¹) = (1 - X ^ (3 * 3 * k))⁻¹ := by
      have h1 : scale3 (1 - X ^ (3 * 1 * k)) = 1 - X ^ (3 * 3 * k) := by
        rw [map_sub, map_one, hscale_X_pow]; congr 2; ring
      have hmul : scale3 ((1 - X ^ (3 * 1 * k))⁻¹) * (1 - X ^ (3 * 3 * k)) = 1 := by
        rw [← h1, ← map_mul, PowerSeries.inv_mul_cancel _ hc1, map_one]
      have hmul2 := congrArg (· * (1 - X ^ (3 * 3 * k))⁻¹) hmul
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc3, mul_one, one_mul] at hmul2
      exact hmul2
    rw [map_mul, map_pow, map_sub, map_one, hscale_X_pow, hinv_map]
    simp [mul_assoc]
  rw [← hscale_bTrunc]
  simp [scale3]

private lemma fDiv_mul_three (n : ℕ) (hn : 1 ≤ n) : fDiv (3 * n) = fDiv n := by
  unfold fDiv
  rw [← Finset.sum_filter_add_sum_filter_not (3 * n).divisors (fun d => ¬ 3 ∣ d)]
  have hzero : (∑ d ∈ (3 * n).divisors.filter (fun d => ¬ ¬ 3 ∣ d), chi3 d * (d : ℚ) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    simp only [Finset.mem_filter, not_not] at hd
    unfold chi3
    rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hd.2), zero_mul]
  rw [hzero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => ¬ 3 ∣ d)]
  have hzero2 : (∑ d ∈ n.divisors.filter (fun d => ¬ ¬ 3 ∣ d), chi3 d * (d : ℚ) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    simp only [Finset.mem_filter, not_not] at hd
    unfold chi3
    rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hd.2), zero_mul]
  rw [hzero2, add_zero]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd3n, _⟩, hndvd⟩
    have hcop : Nat.Coprime d 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd).symm
    exact ⟨⟨hcop.dvd_of_dvd_mul_left hd3n, by omega⟩, hndvd⟩
  · rintro ⟨⟨hdn, _⟩, hndvd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hdn 3, by omega⟩, hndvd⟩

private lemma a_eq_fDiv (n : ℕ) (hn : 1 ≤ n) :
    a n = if 3 ∣ n then 0 else fDiv n := by
  unfold a
  rw [map_sub, coeff_bTrunc_3, coeff_bTrunc_cube n hn]
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3, if_pos h3]
    rcases h3 with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by omega
    rw [Nat.mul_div_cancel_left q (by norm_num)]
    rw [coeff_bTrunc_mono (M := q) le_rfl (by omega) le_rfl, coeff_bTrunc_cube q hq1,
      fDiv_mul_three q hq1]
    ring
  · rw [if_neg h3, if_neg h3]
    ring

private lemma chi3_mul (x y : ℕ) : chi3 (x * y) = chi3 x * chi3 y := by
  unfold chi3
  rw [Nat.mul_mod]
  have hx : x % 3 < 3 := Nat.mod_lt x (by norm_num)
  have hy : y % 3 < 3 := Nat.mod_lt y (by norm_num)
  interval_cases (x % 3) <;> interval_cases (y % 3) <;> norm_num

private lemma fDiv_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    fDiv (m * n) = fDiv m * fDiv n := by
  by_cases hm : m = 0
  · subst hm; simp [fDiv]
  by_cases hn : n = 0
  · subst hn; simp [fDiv]
  unfold fDiv
  rw [Finset.sum_mul]
  have hprod : (∑ a ∈ m.divisors, chi3 a * (a : ℚ) ^ 2 * ∑ b ∈ n.divisors, chi3 b * (b : ℚ) ^ 2) =
      ∑ p ∈ m.divisors ×ˢ n.divisors, chi3 (p.1 * p.2) * ((p.1 * p.2 : ℕ) : ℚ) ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [chi3_mul]; push_cast; ring
  rw [hprod]
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hm hn⟩
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
    dsimp only at heq
    have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero hm)
    have hcop1 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
    have hcop2 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
    have hd1 : a1 ∣ a2 := hcop1.dvd_of_dvd_mul_right ⟨b1, by linarith⟩
    have hd2 : a2 ∣ a1 := hcop2.dvd_of_dvd_mul_right ⟨b2, by linarith⟩
    have ha : a1 = a2 := Nat.dvd_antisymm hd1 hd2
    subst ha
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos heq
    subst hb; rfl
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    rcases Nat.dvd_mul.mp hd.1 with ⟨a, b, ha, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hm⟩, Nat.mem_divisors.mpr ⟨hb, hn⟩⟩), rfl⟩
  · rintro ⟨a, b⟩ _; rfl

lemma solution_main :
    a 1 = 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → a (m * n) = a m * a n) ∧
      (∀ e : ℕ, 1 ≤ e → a (3 ^ e) = 0) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 1 → 1 ≤ e →
        a (p ^ e) = (((p : ℚ) ^ 2) ^ (e + 1) - 1) / ((p : ℚ) ^ 2 - 1)) ∧
      (∀ p e : ℕ, p.Prime → p % 3 = 2 → 1 ≤ e →
        a (p ^ e) = (1 - (-(p : ℚ) ^ 2) ^ (e + 1)) / ((p : ℚ) ^ 2 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq_fDiv 1 le_rfl]
    simp [fDiv, chi3]
  · intro m n hm hn hcop
    rw [a_eq_fDiv (m * n) (by nlinarith), a_eq_fDiv m hm, a_eq_fDiv n hn]
    have h3 : (3 ∣ m * n) ↔ (3 ∣ m ∨ 3 ∣ n) :=
      Nat.Prime.dvd_mul (by decide : Nat.Prime 3)
    by_cases h3m : 3 ∣ m
    · rw [if_pos (h3.mpr (Or.inl h3m)), if_pos h3m, zero_mul]
    · by_cases h3n : 3 ∣ n
      · rw [if_pos (h3.mpr (Or.inr h3n)), if_pos h3n, mul_zero]
      · rw [if_neg (by tauto), if_neg h3m, if_neg h3n, fDiv_mul hcop]
  · intro e he
    rw [a_eq_fDiv (3 ^ e) (Nat.one_le_pow e 3 (by norm_num)),
      if_pos (dvd_pow_self 3 (by omega))]
  · intro p e hp hp3 he
    have hp1 : 1 ≤ p := hp.one_le
    have hndvd : ¬ 3 ∣ p ^ e := by
      intro h
      have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h
      omega
    rw [a_eq_fDiv (p ^ e) (Nat.one_le_pow e p (by omega)), if_neg hndvd]
    unfold fDiv
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hterm : ∀ j ∈ Finset.range (e + 1),
        chi3 (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ 2 = ((p : ℚ) ^ 2) ^ j := by
      intro j _
      have hchi : chi3 (p ^ j) = 1 := by
        unfold chi3
        rw [Nat.pow_mod, hp3, one_pow]
        norm_num
      rw [hchi, one_mul, Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl (fun j hj => by simpa using hterm j hj)]
    have hne : ((p : ℚ) ^ 2) ≠ 1 := by
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    exact geom_sum_eq hne (e + 1)
  · intro p e hp hp3 he
    have hp1 : 1 ≤ p := hp.one_le
    have hndvd : ¬ 3 ∣ p ^ e := by
      intro h
      have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h
      omega
    rw [a_eq_fDiv (p ^ e) (Nat.one_le_pow e p (by omega)), if_neg hndvd]
    unfold fDiv
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hchi : ∀ j : ℕ, chi3 (p ^ j) = (-1 : ℚ) ^ j := by
      intro j
      induction j with
      | zero => simp [chi3]
      | succ k ih =>
        rw [pow_succ, chi3_mul, ih, pow_succ]
        congr 1
        unfold chi3
        rw [hp3]
        norm_num
    have hterm : ∀ j ∈ Finset.range (e + 1),
        chi3 (p ^ j) * ((p ^ j : ℕ) : ℚ) ^ 2 = (-(p : ℚ) ^ 2) ^ j := by
      intro j _
      rw [hchi j, Nat.cast_pow, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
      congr 1; ring
    rw [Finset.sum_congr rfl (fun j hj => by simpa using hterm j hj)]
    have hne : (-(p : ℚ) ^ 2) ≠ 1 := by
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    rw [geom_sum_eq hne (e + 1)]
    have hden : (p : ℚ) ^ 2 + 1 ≠ 0 := by positivity
    have hden' : -(p : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hden, hden']
    ring

end OMA.P_oeis_a181905

theorem OMA.solution : type_of% @OMA.S_oeis_a181905.main :=
  OMA.P_oeis_a181905.solution_main
