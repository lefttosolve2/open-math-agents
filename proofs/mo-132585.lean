import OMAStatements.S_mo_132585
import Mathlib

/-!
# Disproof of MO 132585

We construct an even, bounded, continuous initial datum `u₀` and a bounded,
continuous, antitone reaction `f` that is nowhere locally Hölder continuous of
any positive degree, and prove that the Cauchy problem `u_t - u_{xx} = f(u)`
with `u(x, 0) = u₀(x)` admits no bounded classical solution on any positive
time interval `(0, T]`.
-/

namespace OMA.MO132585Proof

open OMA.S_mo_132585
open MeasureTheory Filter Topology Real

/-! ### Section 1: Nowhere locally Hölder, bounded, continuous, antitone reaction `f` -/

/-- Enumeration of `ℚ` inside `ℝ`. -/
noncomputable def qSeq (n : ℕ) : ℝ :=
  ((Denumerable.ofNat ℚ n : ℚ) : ℝ)

lemma qSeq_injective : Function.Injective qSeq := by
  intro i j h
  have hq : (Denumerable.ofNat ℚ i : ℚ) = Denumerable.ofNat ℚ j := Rat.cast_injective h
  exact (Denumerable.eqv ℚ).symm.injective hq

lemma qSeq_dense : DenseRange qSeq := by
  have hsurj : Function.Surjective (Denumerable.ofNat ℚ) := (Denumerable.eqv ℚ).symm.surjective
  have hrange : Set.range qSeq = Set.range ((↑) : ℚ → ℝ) := by
    ext x
    simp only [Set.mem_range, qSeq]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨Denumerable.ofNat ℚ n, rfl⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨n, rfl⟩ := hsurj r
      exact ⟨n, rfl⟩
  rw [DenseRange, hrange]
  exact Rat.denseRange_cast

/-- Elementary non-Dini antitone building block `θ(s)`. -/
noncomputable def theta (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then -(1 / (1 - Real.log s)) else -1

lemma theta_of_nonpos {s : ℝ} (hs : s ≤ 0) : theta s = 0 := by
  simp [theta, hs]

lemma theta_of_mem_Ioc {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    theta s = -(1 / (1 - Real.log s)) := by
  simp [theta, not_le.mpr h0, h1]

lemma theta_of_ge_one {s : ℝ} (h1 : 1 ≤ s) : theta s = -1 := by
  by_cases h : s = 1
  · subst h; simp [theta]
  · have hlt : 1 < s := lt_of_le_of_ne h1 (Ne.symm h)
    have h0 : ¬ s ≤ 0 := by linarith
    have hn1 : ¬ s ≤ 1 := not_le.mpr hlt
    simp [theta, h0, hn1]

lemma one_sub_log_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : 1 ≤ 1 - Real.log s := by
  have hlog : Real.log s ≤ 0 := Real.log_nonpos (le_of_lt h0) h1
  linarith

lemma theta_bounds (s : ℝ) : -1 ≤ theta s ∧ theta s ≤ 0 := by
  by_cases h0 : s ≤ 0
  · rw [theta_of_nonpos h0]; constructor <;> norm_num
  · push Not at h0
    by_cases h1 : s ≤ 1
    · rw [theta_of_mem_Ioc h0 h1]
      have hd : 1 ≤ 1 - Real.log s := one_sub_log_pos h0 h1
      have hdiv_le : 1 / (1 - Real.log s) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hd
      have hdiv_pos : 0 ≤ 1 / (1 - Real.log s) := by positivity
      constructor <;> linarith
    · push Not at h1
      rw [theta_of_ge_one (le_of_lt h1)]; constructor <;> norm_num

lemma abs_theta_le_one (s : ℝ) : |theta s| ≤ 1 := by
  obtain ⟨h1, h2⟩ := theta_bounds s
  rw [abs_le]; constructor <;> linarith

lemma theta_antitone : Antitone theta := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [theta_of_nonpos hx0]; exact (theta_bounds y).2
  · push Not at hx0
    have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    by_cases hy1 : y ≤ 1
    · have hx1 : x ≤ 1 := le_trans hxy hy1
      rw [theta_of_mem_Ioc hx0 hx1, theta_of_mem_Ioc hy0 hy1]
      have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
      have hdx : 1 ≤ 1 - Real.log x := one_sub_log_pos hx0 hx1
      have hdy : 1 ≤ 1 - Real.log y := one_sub_log_pos hy0 hy1
      have : 1 / (1 - Real.log x) ≤ 1 / (1 - Real.log y) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    · push Not at hy1
      rw [theta_of_ge_one (le_of_lt hy1)]
      exact (theta_bounds x).1

lemma theta_continuous : Continuous theta := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x < 0
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact (theta_of_nonpos (le_of_lt hy)).symm
  · by_cases hxeq0 : x = 0
    · subst hxeq0
      rw [ContinuousAt, theta_of_nonpos le_rfl, Metric.tendsto_nhds]
      intro ε hε
      have hδpos : 0 < Real.exp (1 - 2 / ε) := Real.exp_pos _
      filter_upwards [Metric.ball_mem_nhds 0
        (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hδpos)] with y hy
      rw [Real.dist_eq, sub_zero]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      by_cases hy0 : y ≤ 0
      · rw [theta_of_nonpos hy0, abs_zero]; exact hε
      · push Not at hy0
        have hy1 : y ≤ 1 := by
          have : y < 1 / 2 := (lt_of_le_of_lt (le_abs_self y) hy).trans_le (min_le_left _ _)
          linarith
        rw [theta_of_mem_Ioc hy0 hy1, abs_neg, abs_of_nonneg (by
          have := one_sub_log_pos hy0 hy1; positivity)]
        have hyexp : y < Real.exp (1 - 2 / ε) :=
          (lt_of_le_of_lt (le_abs_self y) hy).trans_le (min_le_right _ _)
        have hlog : Real.log y < 1 - 2 / ε := by
          rwa [Real.log_lt_iff_lt_exp hy0]
        have hden : 2 / ε < 1 - Real.log y := by linarith
        have hden_pos : 0 < 1 - Real.log y := by
          have := one_sub_log_pos hy0 hy1; linarith
        rw [div_lt_iff₀ hden_pos]
        have h2 : (1 : ℝ) < 2 := by norm_num
        have hmul : 2 < ε * (1 - Real.log y) := by
          have := (div_lt_iff₀ hε).mp hden
          linarith
        linarith
    · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx0) (Ne.symm hxeq0)
      by_cases hx1 : x < 1
      · have hcont_mid : ContinuousAt (fun t => -(1 / (1 - Real.log t))) x := by
          have hd : 1 - Real.log x ≠ 0 := by
            have := one_sub_log_pos hxpos (le_of_lt hx1); linarith
          exact ((continuousAt_const.div
            (continuousAt_const.sub (Real.continuousAt_log (ne_of_gt hxpos))) hd)).neg
        refine hcont_mid.congr ?_
        filter_upwards [Ioo_mem_nhds hxpos hx1] with y hy
        exact (theta_of_mem_Ioc hy.1 (le_of_lt hy.2)).symm
      · by_cases hxeq1 : x = 1
        · subst hxeq1
          rw [ContinuousAt, theta_of_ge_one le_rfl]
          have hmid : Tendsto (fun t => -(1 / (1 - Real.log t))) (𝓝 1) (𝓝 (-1)) := by
            have h1 : ContinuousAt (fun t => -(1 / (1 - Real.log t))) 1 := by
              have hd : 1 - Real.log 1 ≠ 0 := by simp
              exact ((continuousAt_const.div
                (continuousAt_const.sub (Real.continuousAt_log one_ne_zero)) hd)).neg
            simpa [ContinuousAt] using h1
          rw [Metric.tendsto_nhds] at hmid ⊢
          intro ε hε
          filter_upwards [hmid ε hε, Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy hy0
          by_cases hy1 : y ≤ 1
          · rwa [theta_of_mem_Ioc hy0 hy1]
          · rw [theta_of_ge_one (le_of_lt (not_le.mp hy1)), dist_self]; exact hε
        · have hxgt1 : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hxeq1)
          refine ContinuousAt.congr (f := fun _ => (-1 : ℝ)) continuousAt_const ?_
          filter_upwards [Ioi_mem_nhds hxgt1] with y hy
          exact (theta_of_ge_one (le_of_lt hy)).symm

lemma theta_lipschitz_on_Ici {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |theta x - theta y| ≤ (1 / a) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (theta x), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  by_cases hx1 : 1 ≤ x
  · have hy1 : 1 ≤ y := le_trans hx1 hxy
    rw [theta_of_ge_one hx1, theta_of_ge_one hy1, sub_self, abs_zero]
    positivity
  · push Not at hx1
    set y' := min y 1
    have hy'1 : y' ≤ 1 := min_le_right _ _
    have hxy' : x ≤ y' := le_min hxy (le_of_lt hx1)
    have hty : theta y = theta y' := by
      by_cases hy1 : y ≤ 1
      · simp [y', min_eq_left hy1]
      · push Not at hy1
        simp [y', min_eq_right (le_of_lt hy1), theta_of_ge_one (le_of_lt hy1),
          theta_of_ge_one le_rfl]
    rw [hty]
    have hderiv : ∀ t ∈ Set.Icc x y',
        HasDerivAt (fun s => -(1 / (1 - Real.log s)))
          (-(1 / (t * (1 - Real.log t) ^ 2))) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha (le_trans hx ht.1)
      have ht1 : t ≤ 1 := le_trans ht.2 hy'1
      have hd : 1 - Real.log t ≠ 0 := by have := one_sub_log_pos ht0 ht1; linarith
      have hlog : HasDerivAt (fun s : ℝ => 1 - Real.log s) (0 - t⁻¹) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
      have hinv : HasDerivAt (fun s : ℝ => (1 - Real.log s)⁻¹)
          (-(0 - t⁻¹) / (1 - Real.log t) ^ 2) t := hlog.inv hd
      have hneg : HasDerivAt (fun s : ℝ => -((1 - Real.log s)⁻¹))
          (-(-(0 - t⁻¹) / (1 - Real.log t) ^ 2)) t := hinv.neg
      have hfeq : (fun s : ℝ => -((1 - Real.log s)⁻¹)) = fun s => -(1 / (1 - Real.log s)) := by
        ext s; rw [one_div]
      have hdeq : -(-(0 - t⁻¹) / (1 - Real.log t) ^ 2) = -(1 / (t * (1 - Real.log t) ^ 2)) := by
        field_simp [ne_of_gt ht0, hd]
        ring
      rw [hfeq, hdeq] at hneg
      exact hneg
    have hbound : ∀ t ∈ Set.Ico x y',
        ‖-(1 / (t * (1 - Real.log t) ^ 2))‖ ≤ 1 / a := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha (le_trans hx ht.1)
      have ht1 : t ≤ 1 := le_trans (le_of_lt ht.2) hy'1
      have hd : 1 ≤ 1 - Real.log t := one_sub_log_pos ht0 ht1
      have hta : a ≤ t := le_trans hx ht.1
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      refine one_div_le_one_div_of_le ha ?_
      have hsq : 1 ≤ (1 - Real.log t) ^ 2 := by nlinarith
      nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => -(1 / (1 - Real.log s)))
      (f' := fun t => -(1 / (t * (1 - Real.log t) ^ 2)))
      (s := Set.Icc x y')
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le ha (le_trans hx ht.1)
        have ht1 : t ≤ 1 := le_trans ht.2 hy'1
        have hd : 1 ≤ 1 - Real.log t := one_sub_log_pos ht0 ht1
        have hta : a ≤ t := le_trans hx ht.1
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        refine one_div_le_one_div_of_le ha ?_
        have hsq : 1 ≤ (1 - Real.log t) ^ 2 := by nlinarith
        nlinarith)
      (convex_Icc x y')
      (Set.left_mem_Icc.mpr hxy')
      (Set.right_mem_Icc.mpr hxy')
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm] at hmvt
    rw [theta_of_mem_Ioc (lt_of_lt_of_le ha hx) (le_of_lt hx1),
        theta_of_mem_Ioc (lt_of_lt_of_le ha (le_trans hx hxy')) hy'1]
    have hdiff : |y' - x| ≤ |x - y| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxy'), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      have : y' ≤ y := min_le_left _ _
      linarith
    exact le_trans hmvt (mul_le_mul_of_nonneg_left hdiff (by positivity))

lemma theta_lipschitz_away {a x y : ℝ} (ha : 0 < a)
    (hdist : ∀ t ∈ Set.uIcc x y, a ≤ |t|) :
    |theta x - theta y| ≤ (1 / a) * |x - y| := by
  by_cases hx : x ≤ 0
  · by_cases hy : y ≤ 0
    · rw [theta_of_nonpos hx, theta_of_nonpos hy, sub_self, abs_zero]; positivity
    · push Not at hy
      have h0mem : (0 : ℝ) ∈ Set.uIcc x y := by
        rw [Set.uIcc_of_le (le_trans hx (le_of_lt hy))]
        exact ⟨hx, le_of_lt hy⟩
      have := hdist 0 h0mem
      simp at this; linarith
  · push Not at hx
    by_cases hy : y ≤ 0
    · have h0mem : (0 : ℝ) ∈ Set.uIcc x y := by
        rw [Set.uIcc_of_ge (le_trans hy (le_of_lt hx))]
        exact ⟨hy, le_of_lt hx⟩
      have := hdist 0 h0mem
      simp at this; linarith
    · push Not at hy
      have hxa : a ≤ x := by
        have := hdist x Set.left_mem_uIcc
        rwa [abs_of_pos hx] at this
      have hya : a ≤ y := by
        have := hdist y Set.right_mem_uIcc
        rwa [abs_of_pos hy] at this
      exact theta_lipschitz_on_Ici ha hxa hya

/-- Rapidly decaying positive weights tuned to pairwise rational separations. -/
noncomputable def wSeq (j : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ (j + 1) * ∏ i ∈ Finset.range j, min 1 ((qSeq j - qSeq i) ^ 2)

lemma wSeq_pos (j : ℕ) : 0 < wSeq j := by
  unfold wSeq
  refine mul_pos (by positivity) ?_
  refine Finset.prod_pos fun i hi => ?_
  have hij : j ≠ i := ne_of_gt (Finset.mem_range.mp hi)
  have hne : qSeq j - qSeq i ≠ 0 := sub_ne_zero.mpr (fun h => hij (qSeq_injective h))
  exact lt_min zero_lt_one (sq_pos_of_ne_zero hne)

lemma wSeq_le_pow (j : ℕ) : wSeq j ≤ ((2 : ℝ)⁻¹) ^ (j + 1) := by
  unfold wSeq
  have hprod : ∏ i ∈ Finset.range j, min (1 : ℝ) ((qSeq j - qSeq i) ^ 2) ≤ 1 :=
    Finset.prod_le_one (fun i _ => le_min zero_le_one (sq_nonneg _))
      (fun i _ => min_le_left _ _)
  nlinarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (j + 1) by positivity]

lemma wSeq_le_sep {i j : ℕ} (hij : i < j) :
    wSeq j ≤ ((2 : ℝ)⁻¹) ^ (j + 1) * min 1 ((qSeq j - qSeq i) ^ 2) := by
  unfold wSeq
  have hmem : i ∈ Finset.range j := Finset.mem_range.mpr hij
  rw [← Finset.mul_prod_erase (Finset.range j) _ hmem]
  have hprod : ∏ k ∈ (Finset.range j).erase i, min (1 : ℝ) ((qSeq j - qSeq k) ^ 2) ≤ 1 :=
    Finset.prod_le_one (fun k _ => le_min zero_le_one (sq_nonneg _))
      (fun k _ => min_le_left _ _)
  have hfac : 0 ≤ ((2 : ℝ)⁻¹) ^ (j + 1) * min (1 : ℝ) ((qSeq j - qSeq i) ^ 2) :=
    mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _))
  calc ((2 : ℝ)⁻¹) ^ (j + 1) *
        (min 1 ((qSeq j - qSeq i) ^ 2) *
          ∏ k ∈ (Finset.range j).erase i, min 1 ((qSeq j - qSeq k) ^ 2))
      = (((2 : ℝ)⁻¹) ^ (j + 1) * min 1 ((qSeq j - qSeq i) ^ 2)) *
          ∏ k ∈ (Finset.range j).erase i, min 1 ((qSeq j - qSeq k) ^ 2) := by ring
    _ ≤ (((2 : ℝ)⁻¹) ^ (j + 1) * min 1 ((qSeq j - qSeq i) ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hprod hfac
    _ = ((2 : ℝ)⁻¹) ^ (j + 1) * min 1 ((qSeq j - qSeq i) ^ 2) := mul_one _

lemma summable_half_pow : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (j + 1)) := by
  have h : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) := by
    simpa [one_div] using summable_geometric_two
  exact (summable_nat_add_iff 1).mpr h

lemma tsum_half_pow : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1)) = 1 := by
  have h1 : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + 1)) = (2 : ℝ)⁻¹ * ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j := by
    rw [← tsum_mul_left]
    congr 1; ext j; ring
  have h2 : (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j) = 2 := by
    simpa [one_div] using tsum_geometric_two
  rw [h1, h2]
  norm_num

/-- The reaction function `f(s) = 2 + ∑_j w_j θ(s - q_j)`. -/
noncomputable def fFun (s : ℝ) : ℝ :=
  2 + ∑' j : ℕ, wSeq j * theta (s - qSeq j)

lemma fFun_term_norm_le (j : ℕ) (s : ℝ) :
    ‖wSeq j * theta (s - qSeq j)‖ ≤ ((2 : ℝ)⁻¹) ^ (j + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wSeq_pos j)]
  calc wSeq j * |theta (s - qSeq j)|
      ≤ wSeq j * 1 := mul_le_mul_of_nonneg_left (abs_theta_le_one _) (le_of_lt (wSeq_pos j))
    _ = wSeq j := mul_one _
    _ ≤ ((2 : ℝ)⁻¹) ^ (j + 1) := wSeq_le_pow j

lemma fFun_summable (s : ℝ) : Summable (fun j => wSeq j * theta (s - qSeq j)) :=
  Summable.of_norm_bounded summable_half_pow (fun j => fFun_term_norm_le j s)

lemma fFun_continuous : Continuous fFun := by
  unfold fFun
  refine continuous_const.add ?_
  exact continuous_tsum
    (fun j => continuous_const.mul (theta_continuous.comp (continuous_id.sub continuous_const)))
    summable_half_pow
    (fun j s => fFun_term_norm_le j s)

lemma fFun_bounds (s : ℝ) : 1 ≤ fFun s ∧ fFun s ≤ 2 := by
  unfold fFun
  have hle : ∑' j : ℕ, wSeq j * theta (s - qSeq j) ≤ 0 := by
    have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := by simp
    rw [h0]
    exact (fFun_summable s).tsum_le_tsum
      (fun j => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (wSeq_pos j)) (theta_bounds _).2)
      summable_zero
  have hge : -1 ≤ ∑' j : ℕ, wSeq j * theta (s - qSeq j) := by
    have h1 : (-1 : ℝ) = ∑' j : ℕ, -(((2 : ℝ)⁻¹) ^ (j + 1)) := by
      rw [tsum_neg, tsum_half_pow]
    rw [h1]
    exact summable_half_pow.neg.tsum_le_tsum
      (fun j => by
        have hw := wSeq_le_pow j
        have ht := (theta_bounds (s - qSeq j)).1
        have hwp := le_of_lt (wSeq_pos j)
        nlinarith)
      (fFun_summable s)
  constructor <;> linarith

lemma fFun_bounded : IsBoundedFun fFun :=
  ⟨2, fun s => by
    obtain ⟨h1, h2⟩ := fFun_bounds s
    rw [abs_le]; constructor <;> linarith⟩

lemma fFun_antitone : Antitone fFun := by
  intro x y hxy
  unfold fFun
  have hle : ∑' j : ℕ, wSeq j * theta (y - qSeq j) ≤ ∑' j : ℕ, wSeq j * theta (x - qSeq j) :=
    (fFun_summable y).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (theta_antitone (sub_le_sub_right hxy _))
        (le_of_lt (wSeq_pos j)))
      (fFun_summable x)
  linarith

lemma fFun_sub_ge_single (m : ℕ) {s : ℝ} (hs : qSeq m ≤ s) :
    wSeq m * (-theta (s - qSeq m)) ≤ fFun (qSeq m) - fFun s := by
  unfold fFun
  have hdiff : (2 + ∑' j, wSeq j * theta (qSeq m - qSeq j)) -
      (2 + ∑' j, wSeq j * theta (s - qSeq j)) =
      ∑' j, wSeq j * (theta (qSeq m - qSeq j) - theta (s - qSeq j)) := by
    rw [add_sub_add_left_eq_sub, ← (fFun_summable (qSeq m)).tsum_sub (fFun_summable s)]
    congr 1; ext j; ring
  rw [hdiff]
  have hsum : Summable (fun j => wSeq j * (theta (qSeq m - qSeq j) - theta (s - qSeq j))) := by
    simpa [mul_sub] using (fFun_summable (qSeq m)).sub (fFun_summable s)
  have hnonneg : ∀ j, 0 ≤ wSeq j * (theta (qSeq m - qSeq j) - theta (s - qSeq j)) := fun j =>
    mul_nonneg (le_of_lt (wSeq_pos j))
      (sub_nonneg.mpr (theta_antitone (sub_le_sub_right hs _)))
  have hle := hsum.le_tsum m (fun j _ => hnonneg j)
  simpa [sub_self, theta_of_nonpos le_rfl] using hle

lemma fFun_nowhere_holder : ∀ x α : ℝ, 0 < α → ¬ IsLocallyHolderAt fFun α x := by
  intro x α hα ⟨δ, hδ, C, hC⟩
  obtain ⟨m, hm⟩ := qSeq_dense.exists_dist_lt x (half_pos hδ)
  rw [Real.dist_eq] at hm
  set K := max C 0 + 1
  have hKpos : 0 < K := by positivity
  -- Choose small t > 0 so that t < min (δ/2) 1 and K * t ^ α * (1 - log t) < wSeq m
  have htend : Tendsto (fun t : ℝ => t ^ α * (1 - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα))
      rw [ContinuousAt, Real.zero_rpow (ne_of_gt hα)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t ^ α * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun u : ℝ => Real.log u / u ^ α) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
      have hcomp := hlog.comp tendsto_inv_nhdsGT_zero
      have hneg := hcomp.neg
      simp only [neg_zero] at hneg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht
      simp only [Function.comp_apply, Real.log_inv, Real.inv_rpow (le_of_lt ht), div_inv_eq_mul]
      ring
    have hsub := h1.sub h2
    simp only [sub_zero] at hsub
    refine hsub.congr fun t => by ring
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ α * (1 - Real.log t) < wSeq m / K :=
    htend.eventually (gt_mem_nhds (div_pos (wSeq_pos m) hKpos))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min (δ / 2) 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min (half_pos hδ) zero_lt_one))
  have hev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht0, ht_lt⟩, ht_small⟩ := ((hev0.and hev2).and hev).exists
  have ht_half : t < δ / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_one : t < 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  set s := qSeq m + t
  have hm' : |qSeq m - x| < δ / 2 := by rwa [abs_sub_comm] at hm
  have hqm_dist : |qSeq m - x| < δ := by linarith
  have hs_dist : |s - x| < δ := by
    have : s - x = (qSeq m - x) + t := by ring
    rw [this]
    calc |(qSeq m - x) + t| ≤ |qSeq m - x| + |t| := abs_add_le _ _
      _ = |qSeq m - x| + t := by rw [abs_of_pos ht0]
      _ < δ / 2 + δ / 2 := add_lt_add hm' ht_half
      _ = δ := add_halves δ
  have hholder := hC s (qSeq m) hs_dist hqm_dist
  have hsq : s - qSeq m = t := by ring
  rw [hsq, abs_of_pos ht0] at hholder
  have hge := fFun_sub_ge_single m (by linarith : qSeq m ≤ s)
  rw [hsq, theta_of_mem_Ioc ht0 (le_of_lt ht_one), neg_neg] at hge
  have habs : fFun (qSeq m) - fFun s ≤ |fFun s - fFun (qSeq m)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hcomb : wSeq m * (1 / (1 - Real.log t)) ≤ C * t ^ α :=
    le_trans hge (le_trans habs hholder)
  have hden : 0 < 1 - Real.log t := by have := one_sub_log_pos ht0 (le_of_lt ht_one); linarith
  have hmul1 : wSeq m ≤ C * t ^ α * (1 - Real.log t) := by
    have := (mul_le_mul_iff_of_pos_right hden).mpr hcomb
    field_simp [ne_of_gt hden] at this
    linarith
  have hmul2 : C * t ^ α * (1 - Real.log t) ≤ K * (t ^ α * (1 - Real.log t)) := by
    have htp : 0 ≤ t ^ α * (1 - Real.log t) := mul_nonneg (by positivity) (le_of_lt hden)
    have hCK : C ≤ K := by dsimp [K]; linarith [le_max_left C 0]
    nlinarith
  have hmul3 : K * (t ^ α * (1 - Real.log t)) < wSeq m := by
    have := (lt_div_iff₀' hKpos).mp ht_small
    linarith
  linarith

/-- Key Lipschitz remainder bound for `fFun s - fFun (qSeq m) - wSeq m * theta (s - qSeq m)`. -/
lemma fFun_remainder_lipschitz (m : ℕ) :
    ∃ L > 0, ∃ ρ > 0, ∀ s : ℝ, |s - qSeq m| ≤ ρ →
      |fFun s - fFun (qSeq m) - wSeq m * theta (s - qSeq m)| ≤ L * |s - qSeq m| := by
  -- Abstract ρ so elaboration never unfolds the finite product
  obtain ⟨ρ, hρ_pos, hρ_le_half, hρ_sep⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ j < m, 2 * ρ ≤ |qSeq m - qSeq j| := by
    refine ⟨min (1 / 2 : ℝ)
        ((1 / 2 : ℝ) * ∏ j ∈ Finset.range m, min 1 |qSeq m - qSeq j|), ?_, min_le_left _ _, ?_⟩
    · refine lt_min (by norm_num) (mul_pos (by norm_num) ?_)
      refine Finset.prod_pos fun j hj => ?_
      have hne : qSeq m - qSeq j ≠ 0 :=
        sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_range.mp hj)) (qSeq_injective h))
      exact lt_min zero_lt_one (abs_pos.mpr hne)
    · intro j hj
      have hmem : j ∈ Finset.range m := Finset.mem_range.mpr hj
      have hprod_le : ∏ k ∈ Finset.range m, min (1 : ℝ) |qSeq m - qSeq k| ≤
          min 1 |qSeq m - qSeq j| := by
        rw [← Finset.mul_prod_erase (Finset.range m) _ hmem]
        have h1 : ∏ k ∈ (Finset.range m).erase j, min (1 : ℝ) |qSeq m - qSeq k| ≤ 1 :=
          Finset.prod_le_one (fun k _ => le_min zero_le_one (abs_nonneg _))
            (fun k _ => min_le_left _ _)
        have h2 : 0 ≤ min (1 : ℝ) |qSeq m - qSeq j| := le_min zero_le_one (abs_nonneg _)
        nlinarith
      have hle : min (1 / 2 : ℝ) ((1 / 2 : ℝ) * ∏ k ∈ Finset.range m, min 1 |qSeq m - qSeq k|) ≤
          (1 / 2) * min 1 |qSeq m - qSeq j| :=
        le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hprod_le (by norm_num))
      have := le_trans hle (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      linarith
  refine ⟨(m : ℝ) / ρ + 4, by positivity, ρ, hρ_pos, ?_⟩
  intro s hs
  -- Rewrite the remainder as a tsum with the m-th term zeroed out
  let g : ℕ → ℝ := fun j =>
    if j = m then 0 else wSeq j * (theta (s - qSeq j) - theta (qSeq m - qSeq j))
  have hsum_all : Summable (fun j => wSeq j * (theta (s - qSeq j) - theta (qSeq m - qSeq j))) := by
    simpa [mul_sub] using (fFun_summable s).sub (fFun_summable (qSeq m))
  have hsum_g : Summable g := by
    refine hsum_all.norm.of_norm_bounded ?_
    intro j; dsimp [g]; split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hrem_eq : fFun s - fFun (qSeq m) - wSeq m * theta (s - qSeq m) = ∑' j, g j := by
    have h1 : fFun s - fFun (qSeq m) =
        ∑' j, wSeq j * (theta (s - qSeq j) - theta (qSeq m - qSeq j)) := by
      unfold fFun
      rw [add_sub_add_left_eq_sub, ← (fFun_summable s).tsum_sub (fFun_summable (qSeq m))]
      congr 1; ext j; ring
    rw [h1]
    let single : ℕ → ℝ := fun j =>
      if j = m then wSeq m * (theta (s - qSeq m) - theta (qSeq m - qSeq m)) else 0
    have hsingle : Summable single :=
      summable_of_ne_finset_zero (s := {m}) (fun j hj => by
        simp only [Finset.mem_singleton] at hj; exact if_neg hj)
    have htsingle : ∑' j, single j =
        wSeq m * (theta (s - qSeq m) - theta (qSeq m - qSeq m)) := by
      rw [tsum_eq_single m (fun j hj => if_neg hj)]
      exact if_pos rfl
    have hsplit : (∑' j, wSeq j * (theta (s - qSeq j) - theta (qSeq m - qSeq j))) =
        wSeq m * (theta (s - qSeq m) - theta (qSeq m - qSeq m)) + ∑' j, g j := by
      rw [← htsingle, ← hsingle.tsum_add hsum_g]
      congr 1; ext j; dsimp [single, g]; split_ifs with h
      · subst h; ring
      · ring
    rw [hsplit, sub_self, theta_of_nonpos le_rfl, sub_zero]
    ring
  rw [hrem_eq]
  -- Bound each |g j| by b j
  let b : ℕ → ℝ := fun j =>
    (if j < m then 1 / ρ else 4 * ((2 : ℝ)⁻¹) ^ (j + 1)) * |s - qSeq m|
  have hsum_b : Summable b := by
    have htail : Summable (fun j : ℕ => 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m|) :=
      (summable_half_pow.mul_left 4).mul_right |s - qSeq m|
    have h1 : Summable (fun j : ℕ => if j < m then (1 / ρ) * |s - qSeq m| else 0) :=
      summable_of_ne_finset_zero (s := Finset.range m) (fun j hj => by
        rw [Finset.mem_range] at hj; rw [if_neg hj])
    refine (h1.add htail).of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    · dsimp [b]; split_ifs <;> positivity
    · dsimp [b]; split_ifs
      · have : 0 ≤ 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m| := by positivity
        linarith
      · linarith
  have hg_le_b : ∀ j, |g j| ≤ b j := by
    intro j
    by_cases hjm : j = m
    · subst hjm; simp only [g, ↓reduceIte, abs_zero, b]; split_ifs <;> positivity
    · dsimp [g]; rw [if_neg hjm, abs_mul, abs_of_pos (wSeq_pos j)]
      by_cases hlt : j < m
      · dsimp [b]; rw [if_pos hlt]
        have hsep : 2 * ρ ≤ |qSeq m - qSeq j| := hρ_sep j hlt
        have haway : ∀ t ∈ Set.uIcc (s - qSeq j) (qSeq m - qSeq j), ρ ≤ |t| := by
          intro t ht
          have hdist : |t - (qSeq m - qSeq j)| ≤ |s - qSeq m| := by
            have h1 := Set.mem_uIcc.mp ht
            rcases h1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · rw [abs_le]; constructor
              · linarith [neg_abs_le (s - qSeq m)]
              · linarith [abs_nonneg (s - qSeq m)]
            · rw [abs_le]; constructor
              · linarith [abs_nonneg (s - qSeq m)]
              · linarith [le_abs_self (s - qSeq m)]
          have htri : |qSeq m - qSeq j| - |t - (qSeq m - qSeq j)| ≤ |t| := by
            have := abs_sub_abs_le_abs_sub (qSeq m - qSeq j) (qSeq m - qSeq j - t)
            have h2 : (qSeq m - qSeq j) - (qSeq m - qSeq j - t) = t := by ring
            rw [h2, abs_sub_comm (qSeq m - qSeq j) t] at this
            linarith
          linarith
        have hlip := theta_lipschitz_away hρ_pos haway
        have hsub : (s - qSeq j) - (qSeq m - qSeq j) = s - qSeq m := by ring
        rw [hsub] at hlip
        have hw1 : wSeq j ≤ 1 := by
          have := wSeq_le_pow j
          have hpow : ((2 : ℝ)⁻¹) ^ (j + 1) ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        calc wSeq j * |theta (s - qSeq j) - theta (qSeq m - qSeq j)|
            ≤ 1 * ((1 / ρ) * |s - qSeq m|) :=
              mul_le_mul hw1 hlip (abs_nonneg _) zero_le_one
          _ = (1 / ρ) * |s - qSeq m| := one_mul _
      · have hgt : m < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hjm)
        dsimp [b]; rw [if_neg hlt]
        set r := |s - qSeq m|
        have hr_le : r ≤ 1 / 2 := le_trans hs hρ_le_half
        have hw_sep := wSeq_le_sep hgt
        by_cases hclose : |qSeq j - qSeq m| < 2 * r
        · have htd : |theta (s - qSeq j) - theta (qSeq m - qSeq j)| ≤ 1 := by
            obtain ⟨h1, h2⟩ := theta_bounds (s - qSeq j)
            obtain ⟨h3, h4⟩ := theta_bounds (qSeq m - qSeq j)
            rw [abs_le]; constructor <;> linarith
          have hmin : min (1 : ℝ) ((qSeq j - qSeq m) ^ 2) ≤ 4 * r := by
            have hsq : (qSeq j - qSeq m) ^ 2 ≤ 4 * r ^ 2 := by
              rw [← sq_abs (qSeq j - qSeq m)]
              have hle : |qSeq j - qSeq m| ≤ 2 * r := le_of_lt hclose
              have hnn : 0 ≤ |qSeq j - qSeq m| := abs_nonneg _
              nlinarith
            have hr2 : r ^ 2 ≤ r := by nlinarith [abs_nonneg (s - qSeq m)]
            exact le_trans (min_le_right _ _) (by nlinarith)
          calc wSeq j * |theta (s - qSeq j) - theta (qSeq m - qSeq j)|
              ≤ wSeq j * 1 := mul_le_mul_of_nonneg_left htd (le_of_lt (wSeq_pos j))
            _ = wSeq j := mul_one _
            _ ≤ ((2 : ℝ)⁻¹) ^ (j + 1) * (4 * r) :=
                le_trans hw_sep (mul_le_mul_of_nonneg_left hmin (by positivity))
            _ = 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * r := by ring
        · push Not at hclose
          set d := |qSeq j - qSeq m|
          have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (fun h => hjm (qSeq_injective h)))
          have haway : ∀ t ∈ Set.uIcc (s - qSeq j) (qSeq m - qSeq j), (d / 2) ≤ |t| := by
            intro t ht
            have h1 := Set.mem_uIcc.mp ht
            have hdist : |t - (qSeq m - qSeq j)| ≤ r := by
              rcases h1 with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · rw [abs_le]; constructor
                · linarith [neg_abs_le (s - qSeq m)]
                · linarith [abs_nonneg (s - qSeq m)]
              · rw [abs_le]; constructor
                · linarith [abs_nonneg (s - qSeq m)]
                · linarith [le_abs_self (s - qSeq m)]
            have htri : d - |t - (qSeq m - qSeq j)| ≤ |t| := by
              have hq : |qSeq m - qSeq j| = d := by rw [abs_sub_comm]
              have := abs_sub_abs_le_abs_sub (qSeq m - qSeq j) (qSeq m - qSeq j - t)
              have h2 : (qSeq m - qSeq j) - (qSeq m - qSeq j - t) = t := by ring
              rw [h2, hq, abs_sub_comm (qSeq m - qSeq j) t] at this
              linarith
            linarith
          have hlip := theta_lipschitz_away (half_pos hd_pos) haway
          have hsub : (s - qSeq j) - (qSeq m - qSeq j) = s - qSeq m := by ring
          rw [hsub] at hlip
          have hprod_le : min (1 : ℝ) ((qSeq j - qSeq m) ^ 2) * (1 / (d / 2)) ≤ 4 := by
            have hdsq : (qSeq j - qSeq m) ^ 2 = d ^ 2 := by rw [← sq_abs]
            rw [hdsq]
            by_cases hd1 : d ≤ 1
            · calc min (1 : ℝ) (d ^ 2) * (1 / (d / 2))
                  ≤ d ^ 2 * (2 / d) := by
                    have : 1 / (d / 2) = 2 / d := by field_simp [ne_of_gt hd_pos]
                    rw [this]
                    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                _ = 2 * d := by field_simp [ne_of_gt hd_pos]
                _ ≤ 4 := by linarith
            · push Not at hd1
              calc min (1 : ℝ) (d ^ 2) * (1 / (d / 2))
                  ≤ 1 * (2 / d) := by
                    have : 1 / (d / 2) = 2 / d := by field_simp [ne_of_gt hd_pos]
                    rw [this]
                    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
                _ = 2 / d := one_mul _
                _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one (le_of_lt hd1)
                _ ≤ 4 := by norm_num
          calc wSeq j * |theta (s - qSeq j) - theta (qSeq m - qSeq j)|
              ≤ (((2 : ℝ)⁻¹) ^ (j + 1) * min 1 ((qSeq j - qSeq m) ^ 2)) *
                  ((1 / (d / 2)) * r) :=
                mul_le_mul hw_sep hlip (abs_nonneg _)
                  (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))
            _ = ((2 : ℝ)⁻¹) ^ (j + 1) * (min 1 ((qSeq j - qSeq m) ^ 2) * (1 / (d / 2))) * r := by
                ring
            _ ≤ ((2 : ℝ)⁻¹) ^ (j + 1) * 4 * r :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (abs_nonneg _)
            _ = 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * r := by ring
  have htsum_abs : |∑' j, g j| ≤ ∑' j, b j := by
    calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hsum_g.norm
      _ ≤ ∑' j, b j := hsum_g.norm.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hg_le_b j)
          hsum_b
  -- Evaluate upper bound on ∑' j, b j
  have hb_le : ∑' j, b j ≤ ((m : ℝ) / ρ + 4) * |s - qSeq m| := by
    have hsplit : ∀ j, b j ≤
        (if j < m then (1 / ρ) * |s - qSeq m| else 0) +
        4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m| := by
      intro j; dsimp [b]; split_ifs
      · have : 0 ≤ 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m| := by positivity
        linarith
      · linarith
    have hs1 : Summable (fun j : ℕ => if j < m then (1 / ρ) * |s - qSeq m| else 0) :=
      summable_of_ne_finset_zero (s := Finset.range m) (fun j hj => by
        rw [Finset.mem_range] at hj; rw [if_neg hj])
    have hs2 : Summable (fun j : ℕ => 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m|) :=
      (summable_half_pow.mul_left 4).mul_right |s - qSeq m|
    calc ∑' j, b j
        ≤ ∑' j, ((if j < m then (1 / ρ) * |s - qSeq m| else 0) +
            4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m|) :=
          hsum_b.tsum_le_tsum hsplit (hs1.add hs2)
      _ = (∑' j, if j < m then (1 / ρ) * |s - qSeq m| else 0) +
          ∑' j, 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m| := hs1.tsum_add hs2
      _ = (m : ℝ) * ((1 / ρ) * |s - qSeq m|) + 4 * |s - qSeq m| := by
          have ht1 : (∑' j, if j < m then (1 / ρ) * |s - qSeq m| else 0) =
              (m : ℝ) * ((1 / ρ) * |s - qSeq m|) := by
            rw [tsum_eq_sum (s := Finset.range m) (fun j hj => by
              rw [Finset.mem_range] at hj; rw [if_neg hj])]
            have hcongr : ∑ j ∈ Finset.range m, (if j < m then (1 / ρ) * |s - qSeq m| else 0) =
                ∑ _j ∈ Finset.range m, ((1 / ρ) * |s - qSeq m|) :=
              Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
            rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have ht2 : (∑' j, 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m|) = 4 * |s - qSeq m| := by
            have : (fun j : ℕ => 4 * ((2 : ℝ)⁻¹) ^ (j + 1) * |s - qSeq m|) =
                fun j => (4 * |s - qSeq m|) * ((2 : ℝ)⁻¹) ^ (j + 1) := by ext j; ring
            rw [this, tsum_mul_left, tsum_half_pow, mul_one]
          rw [ht1, ht2]
      _ = ((m : ℝ) / ρ + 4) * |s - qSeq m| := by ring
  exact le_trans htsum_abs hb_le

/-! ### Section 2: Even oscillating initial datum `u₀` and exact heat-kernel convolution -/

/-- Super-exponentially shrinking spatial scales `σ_k = 10^{-(k+1)^2}`. -/
noncomputable def sigmaSeq (k : ℕ) : ℝ :=
  ((10 : ℝ)⁻¹) ^ ((k + 1) ^ 2)

/-- Geometric amplitudes `a_k = 2^{-(k+1)}`. -/
noncomputable def ampSeq (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ (k + 1)

lemma sigmaSeq_pos (k : ℕ) : 0 < sigmaSeq k := by unfold sigmaSeq; positivity

lemma sigmaSeq_le_one (k : ℕ) : sigmaSeq k ≤ 1 := by
  unfold sigmaSeq; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma ampSeq_pos (k : ℕ) : 0 < ampSeq k := by unfold ampSeq; positivity

/-- Difference of two concentric Gaussians at scale `σ`. -/
noncomputable def gaussDiff (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * σ ^ 2)) - Real.exp (-x ^ 2 / σ ^ 2)

lemma gaussDiff_bounds {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ gaussDiff σ x ∧ gaussDiff σ x ≤ 1 := by
  unfold gaussDiff
  have h1 : -x ^ 2 / σ ^ 2 ≤ -x ^ 2 / (4 * σ ^ 2) := by
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    rw [div_le_div_iff₀ hσ2 (by positivity)]
    nlinarith
  have hexp_le : Real.exp (-x ^ 2 / σ ^ 2) ≤ Real.exp (-x ^ 2 / (4 * σ ^ 2)) :=
    Real.exp_le_exp.mpr h1
  have hexp_le1 : Real.exp (-x ^ 2 / (4 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
      (by positivity))
  have hexp_pos : 0 < Real.exp (-x ^ 2 / σ ^ 2) := Real.exp_pos _
  constructor <;> linarith

lemma abs_gaussDiff_le_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : |gaussDiff σ x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := gaussDiff_bounds hσ x
  rw [abs_le]; constructor <;> linarith

/-- Even bounded continuous oscillating initial datum `u₀`. -/
noncomputable def u0Fun (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x

lemma u0Fun_term_norm_le (k : ℕ) (x : ℝ) :
    ‖(-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x‖ ≤ ((2 : ℝ)⁻¹) ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (ampSeq_pos k)]
  calc ampSeq k * |gaussDiff (sigmaSeq k) x|
      ≤ ampSeq k * 1 := mul_le_mul_of_nonneg_left (abs_gaussDiff_le_one (sigmaSeq_pos k) x)
          (le_of_lt (ampSeq_pos k))
    _ = ((2 : ℝ)⁻¹) ^ (k + 1) := by simp [ampSeq]

lemma u0Fun_summable (x : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x) :=
  Summable.of_norm_bounded summable_half_pow (fun k => u0Fun_term_norm_le k x)

lemma u0Fun_continuous : Continuous u0Fun := by
  unfold u0Fun
  refine continuous_tsum (fun k => ?_) summable_half_pow u0Fun_term_norm_le
  refine continuous_const.mul ?_
  unfold gaussDiff
  exact (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).sub
    (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))

lemma u0Fun_even (x : ℝ) : u0Fun (-x) = u0Fun x := by
  unfold u0Fun gaussDiff
  congr 1; ext k; simp

lemma u0Fun_abs_le_one (x : ℝ) : |u0Fun x| ≤ 1 := by
  unfold u0Fun
  calc |∑' k, (-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x|
      = ‖∑' k, (-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖(-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) x‖ :=
        norm_tsum_le_tsum_norm (u0Fun_summable x).norm
    _ ≤ ∑' k, ((2 : ℝ)⁻¹) ^ (k + 1) :=
        (u0Fun_summable x).norm.tsum_le_tsum (fun k => u0Fun_term_norm_le k x) summable_half_pow
    _ = 1 := tsum_half_pow

lemma u0Fun_bounded : IsBoundedFun u0Fun := ⟨1, u0Fun_abs_le_one⟩

/-- The 1D heat kernel `K(τ, y) = (4πτ)^{-1/2} exp(-y² / (4τ))`. -/
noncomputable def heatK (τ y : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * τ))

lemma heatK_continuous (τ : ℝ) : Continuous (heatK τ) :=
  continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))

lemma gaussDiff_continuous (σ : ℝ) : Continuous (gaussDiff σ) :=
  (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).sub
    (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))

lemma heatK_pos {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : 0 < heatK τ y := by
  unfold heatK
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

lemma heatK_nonneg {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : 0 ≤ heatK τ y :=
  le_of_lt (heatK_pos hτ y)

lemma heatK_neg (τ y : ℝ) : heatK τ (-y) = heatK τ y := by
  simp [heatK]

lemma integral_heatK {τ : ℝ} (hτ : 0 < τ) : ∫ y : ℝ, heatK τ y = 1 := by
  unfold heatK
  rw [integral_const_mul]
  have h1 : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * τ))) =
      fun y => Real.exp (-((4 * τ)⁻¹) * y ^ 2) := by
    ext y; congr 1; ring
  rw [h1, integral_gaussian ((4 * τ)⁻¹)]
  have h2 : Real.pi / (4 * τ)⁻¹ = 4 * Real.pi * τ := by
    field_simp [ne_of_gt hτ]
  rw [h2, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]

lemma integrable_heatK {τ : ℝ} (hτ : 0 < τ) : Integrable (heatK τ) := by
  have h1 : heatK τ = fun y => (Real.sqrt (4 * Real.pi * τ))⁻¹ *
      Real.exp (-((4 * τ)⁻¹) * y ^ 2) := by
    ext y; unfold heatK; congr 2; ring
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma integral_heatK_mul_exp {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    ∫ y : ℝ, heatK τ (-y) * Real.exp (-y ^ 2 / (4 * b ^ 2)) =
      b / Real.sqrt (b ^ 2 + τ) := by
  have h1 : (fun y : ℝ => heatK τ (-y) * Real.exp (-y ^ 2 / (4 * b ^ 2))) =
      fun y => (Real.sqrt (4 * Real.pi * τ))⁻¹ *
        Real.exp (-((4 * τ)⁻¹ + (4 * b ^ 2)⁻¹) * y ^ 2) := by
    ext y
    unfold heatK
    rw [neg_sq, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [h1, integral_const_mul, integral_gaussian ((4 * τ)⁻¹ + (4 * b ^ 2)⁻¹)]
  have hsum : (4 * τ)⁻¹ + (4 * b ^ 2)⁻¹ = (b ^ 2 + τ) / (4 * τ * b ^ 2) := by
    field_simp [ne_of_gt hτ, ne_of_gt hb]
  rw [hsum, div_div_eq_mul_div]
  have hnum : Real.pi * (4 * τ * b ^ 2) / (b ^ 2 + τ) =
      (4 * Real.pi * τ) * (b ^ 2 / (b ^ 2 + τ)) := by ring
  rw [hnum, Real.sqrt_mul' (4 * Real.pi * τ) (by positivity), Real.sqrt_div (sq_nonneg b),
      Real.sqrt_sq (le_of_lt hb)]
  have hsq_ne : Real.sqrt (4 * Real.pi * τ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hsq_ne]

lemma integral_heatK_mul_gaussDiff {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    ∫ y : ℝ, heatK τ (-y) * gaussDiff σ y =
      σ / Real.sqrt (σ ^ 2 + τ) - (σ / 2) / Real.sqrt ((σ / 2) ^ 2 + τ) := by
  unfold gaussDiff
  have hsub : (fun y : ℝ => heatK τ (-y) *
      (Real.exp (-y ^ 2 / (4 * σ ^ 2)) - Real.exp (-y ^ 2 / σ ^ 2))) =
      fun y => heatK τ (-y) * Real.exp (-y ^ 2 / (4 * σ ^ 2)) -
        heatK τ (-y) * Real.exp (-y ^ 2 / (4 * (σ / 2) ^ 2)) := by
    ext y; rw [mul_sub]
    congr 2; congr 1; ring
  rw [hsub, integral_sub]
  · rw [integral_heatK_mul_exp hτ hσ, integral_heatK_mul_exp hτ (half_pos hσ)]
  · refine (integrable_heatK hτ).comp_neg.mono' ?_ ?_
    · exact (((heatK_continuous τ).comp continuous_neg).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτ (-y)),
          abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-y ^ 2 / (4 * σ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
          (by positivity))
      simpa using mul_le_mul_of_nonneg_left he (heatK_nonneg hτ (-y))
  · refine (integrable_heatK hτ).comp_neg.mono' ?_ ?_
    · exact (((heatK_continuous τ).comp continuous_neg).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _))).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτ (-y)),
          abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-y ^ 2 / (4 * (σ / 2) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
          (by positivity))
      simpa using mul_le_mul_of_nonneg_left he (heatK_nonneg hτ (-y))

/-- Exact value of the Gaussian convolution of `u₀` at `(0, τ)`. -/
noncomputable def convTerm (τ : ℝ) (k : ℕ) : ℝ :=
  sigmaSeq k / Real.sqrt (sigmaSeq k ^ 2 + τ) -
    (sigmaSeq k / 2) / Real.sqrt ((sigmaSeq k / 2) ^ 2 + τ)

lemma convTerm_nonneg_le_one {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    0 ≤ convTerm τ k ∧ convTerm τ k ≤ 1 := by
  have hσ := sigmaSeq_pos k
  rw [show convTerm τ k = ∫ y : ℝ, heatK τ (-y) * gaussDiff (sigmaSeq k) y from
    (integral_heatK_mul_gaussDiff hτ hσ).symm]
  constructor
  · exact integral_nonneg fun y => mul_nonneg (heatK_nonneg hτ (-y)) (gaussDiff_bounds hσ y).1
  · calc ∫ y : ℝ, heatK τ (-y) * gaussDiff (sigmaSeq k) y
        ≤ ∫ y : ℝ, heatK τ (-y) := by
          refine integral_mono ?_ (integrable_heatK hτ).comp_neg fun y => ?_
          · refine (integrable_heatK hτ).comp_neg.mono' ?_ ?_
            · exact (((heatK_continuous τ).comp continuous_neg).mul
                (gaussDiff_continuous (sigmaSeq k))).aestronglyMeasurable
            · refine Eventually.of_forall fun z => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτ (-z))]
              simpa using mul_le_mul_of_nonneg_left
                (abs_gaussDiff_le_one hσ z) (heatK_nonneg hτ (-z))
          · simpa using mul_le_mul_of_nonneg_left (gaussDiff_bounds hσ y).2 (heatK_nonneg hτ (-y))
      _ = 1 := by simpa [heatK_neg] using integral_heatK hτ

lemma integral_heatK_mul_u0 {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : ℝ, heatK τ (-y) * u0Fun y = ∑' k : ℕ, (-1 : ℝ) ^ k * ampSeq k * convTerm τ k := by
  have h1 : (fun y : ℝ => heatK τ (-y) * u0Fun y) =
      fun y => ∑' k : ℕ, heatK τ (-y) * ((-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) y) := by
    ext y; unfold u0Fun; rw [← tsum_mul_left]
  rw [h1, integral_tsum]
  · congr 1; ext k
    rw [show (fun y => heatK τ (-y) * ((-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) y)) =
        fun y => ((-1 : ℝ) ^ k * ampSeq k) * (heatK τ (-y) * gaussDiff (sigmaSeq k) y) by
      ext y; ring]
    rw [integral_const_mul, integral_heatK_mul_gaussDiff hτ (sigmaSeq_pos k)]
    rfl
  · intro k
    exact (((heatK_continuous τ).comp continuous_neg).mul
      (continuous_const.mul (gaussDiff_continuous (sigmaSeq k)))).aestronglyMeasurable
  · have hbound : ∀ k : ℕ,
        ∫⁻ y : ℝ, ‖heatK τ (-y) * ((-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) y)‖ₑ ≤
          ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := by
      intro k
      calc ∫⁻ y : ℝ, ‖heatK τ (-y) * ((-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) y)‖ₑ
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal (heatK τ y * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
            refine lintegral_mono fun y => ?_
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (heatK_pos hτ (-y)), heatK_neg]
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using u0Fun_term_norm_le k y) (heatK_nonneg hτ y)
        _ = ENNReal.ofReal (∫ y : ℝ, heatK τ y * ((2 : ℝ)⁻¹) ^ (k + 1)) := by
            rw [ofReal_integral_eq_lintegral_ofReal
              ((integrable_heatK hτ).mul_const _)
              (Eventually.of_forall fun y => mul_nonneg (heatK_nonneg hτ y) (by positivity))]
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := by
            rw [integral_mul_const, integral_heatK hτ, one_mul]
    exact ne_of_lt (calc ∑' k : ℕ, ∫⁻ y : ℝ, ‖heatK τ (-y) *
            ((-1 : ℝ) ^ k * ampSeq k * gaussDiff (sigmaSeq k) y)‖ₑ
        ≤ ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := ENNReal.tsum_le_tsum hbound
      _ = ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_half_pow).symm
      _ = 1 := by rw [tsum_half_pow, ENNReal.ofReal_one]
      _ < ⊤ := ENNReal.one_lt_top)

lemma convTerm_self (m : ℕ) : (1 / 4 : ℝ) ≤ convTerm (sigmaSeq m ^ 2) m := by
  unfold convTerm
  have hσ := sigmaSeq_pos m
  have h1 : sigmaSeq m / Real.sqrt (sigmaSeq m ^ 2 + sigmaSeq m ^ 2) = 1 / Real.sqrt 2 := by
    have : sigmaSeq m ^ 2 + sigmaSeq m ^ 2 = sigmaSeq m ^ 2 * 2 := by ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hσ)]
    field_simp [ne_of_gt hσ]
  have h2 : (sigmaSeq m / 2) / Real.sqrt ((sigmaSeq m / 2) ^ 2 + sigmaSeq m ^ 2) =
      1 / Real.sqrt 5 := by
    have : (sigmaSeq m / 2) ^ 2 + sigmaSeq m ^ 2 = (sigmaSeq m / 2) ^ 2 * 5 := by ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (half_pos hσ))]
    field_simp [ne_of_gt hσ]
  rw [h1, h2]
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs5 : (2.23 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hinv2 : (1 / 1.42 : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs2
  have hinv5 : 1 / Real.sqrt 5 ≤ 1 / 2.23 :=
    one_div_le_one_div_of_le (by norm_num) hs5
  linarith

lemma convTerm_lt_bound (k m : ℕ) :
    convTerm (sigmaSeq m ^ 2) k ≤ 2 * (sigmaSeq m / sigmaSeq k) ^ 2 := by
  unfold convTerm
  set r := (sigmaSeq m / sigmaSeq k) ^ 2
  have hσk := sigmaSeq_pos k
  have hr : 0 ≤ r := sq_nonneg _
  have h1 : sigmaSeq k / Real.sqrt (sigmaSeq k ^ 2 + sigmaSeq m ^ 2) =
      1 / Real.sqrt (1 + r) := by
    have : sigmaSeq k ^ 2 + sigmaSeq m ^ 2 = sigmaSeq k ^ 2 * (1 + r) := by
      dsimp [r]; field_simp [ne_of_gt hσk]
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hσk)]
    field_simp [ne_of_gt hσk]
  have h2 : (sigmaSeq k / 2) / Real.sqrt ((sigmaSeq k / 2) ^ 2 + sigmaSeq m ^ 2) =
      1 / Real.sqrt (1 + 4 * r) := by
    have : (sigmaSeq k / 2) ^ 2 + sigmaSeq m ^ 2 = (sigmaSeq k / 2) ^ 2 * (1 + 4 * r) := by
      dsimp [r]; field_simp [ne_of_gt hσk]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (half_pos hσk))]
    field_simp [ne_of_gt hσk]
  rw [h1, h2]
  -- 1/√(1+r) - 1/√(1+4r) ≤ 1 - 1/√(1+4r) ≤ 2r since (1 - 2r) * √(1+4r) ≤ 1
  have hle1 : 1 / Real.sqrt (1 + r) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hle2 : 1 - 2 * r ≤ 1 / Real.sqrt (1 + 4 * r) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    by_cases h2r : 1 - 2 * r ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h2r (Real.sqrt_nonneg _)) zero_le_one
    · push Not at h2r
      have hsq : ((1 - 2 * r) * Real.sqrt (1 + 4 * r)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [sq_nonneg r]
      nlinarith [mul_nonneg (le_of_lt h2r) (Real.sqrt_nonneg (1 + 4 * r))]
  linarith

lemma convTerm_gt_bound (k m : ℕ) :
    convTerm (sigmaSeq m ^ 2) k ≤ sigmaSeq k / sigmaSeq m := by
  unfold convTerm
  have hσk := sigmaSeq_pos k
  have hσm := sigmaSeq_pos m
  have hsub : 0 ≤ (sigmaSeq k / 2) / Real.sqrt ((sigmaSeq k / 2) ^ 2 + sigmaSeq m ^ 2) := by
    positivity
  have h1 : sigmaSeq k / Real.sqrt (sigmaSeq k ^ 2 + sigmaSeq m ^ 2) ≤ sigmaSeq k / sigmaSeq m := by
    refine div_le_div_of_nonneg_left (le_of_lt hσk) hσm ?_
    rw [Real.le_sqrt (le_of_lt hσm) (by positivity)]
    nlinarith
  linarith

lemma sigmaSeq_ratio_le {a b : ℕ} (hab : a < b) :
    sigmaSeq b / sigmaSeq a ≤ ((10 : ℝ)⁻¹) ^ (2 * b + 1) := by
  unfold sigmaSeq
  have hexp : (a + 1) ^ 2 + (2 * b + 1) ≤ (b + 1) ^ 2 := by
    have : a + 1 ≤ b := hab
    nlinarith
  have hdiv : ((10 : ℝ)⁻¹) ^ ((b + 1) ^ 2) / ((10 : ℝ)⁻¹) ^ ((a + 1) ^ 2) =
      ((10 : ℝ)⁻¹) ^ ((b + 1) ^ 2 - (a + 1) ^ 2) := by
    rw [div_eq_mul_inv, ← pow_sub₀ ((10 : ℝ)⁻¹) (by norm_num) (by omega)]
  rw [hdiv]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma heatK_u0_oscillation (m : ℕ) :
    (3 / 20 : ℝ) * ampSeq m ≤ (-1 : ℝ) ^ m * ∫ y : ℝ, heatK (sigmaSeq m ^ 2) (-y) * u0Fun y := by
  have hτ : 0 < sigmaSeq m ^ 2 := sq_pos_of_pos (sigmaSeq_pos m)
  rw [integral_heatK_mul_u0 hτ, ← tsum_mul_left]
  -- Split off the k = m term
  let term : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * ampSeq k * convTerm (sigmaSeq m ^ 2) k)
  have hsum : Summable term := by
    refine Summable.of_norm_bounded summable_half_pow fun k => ?_
    dsimp [term]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
        one_pow, one_pow, one_mul, one_mul, abs_of_pos (ampSeq_pos k)]
    obtain ⟨h1, h2⟩ := convTerm_nonneg_le_one hτ k
    rw [abs_of_nonneg h1]
    calc ampSeq k * convTerm (sigmaSeq m ^ 2) k ≤ ampSeq k * 1 :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (ampSeq_pos k))
      _ = ((2 : ℝ)⁻¹) ^ (k + 1) := by simp [ampSeq]
  let rem : ℕ → ℝ := fun k => if k = m then 0 else term k
  have hsum_rem : Summable rem := hsum.norm.of_norm_bounded fun k => by
    dsimp [rem]; split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hsplit : (∑' k, term k) = ampSeq m * convTerm (sigmaSeq m ^ 2) m + ∑' k, rem k := by
    let single : ℕ → ℝ := fun k => if k = m then term m else 0
    have hsingle : Summable single :=
      summable_of_ne_finset_zero (s := {m}) (fun k hk => by
        simp only [Finset.mem_singleton] at hk; exact if_neg hk)
    have htm : term m = ampSeq m * convTerm (sigmaSeq m ^ 2) m := by
      dsimp [term]
      have : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * ampSeq m * convTerm (sigmaSeq m ^ 2) m)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (ampSeq m * convTerm (sigmaSeq m ^ 2) m) := by ring
        _ = ampSeq m * convTerm (sigmaSeq m ^ 2) m := by rw [this, one_mul]
    have htsingle : ∑' k, single k = term m := by
      rw [tsum_eq_single m (fun k hk => if_neg hk)]
      exact if_pos rfl
    rw [← htm, ← htsingle, ← hsingle.tsum_add hsum_rem]
    congr 1; ext k; dsimp [single, rem]; split_ifs with h
    · subst h; ring
    · ring
  rw [show (∑' k, (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * ampSeq k * convTerm (sigmaSeq m ^ 2) k)) =
      ∑' k, term k from rfl, hsplit]
  -- Bound |∑' k, rem k| ≤ (1/10) * ampSeq m
  have hrem_le : |∑' k, rem k| ≤ (1 / 10 : ℝ) * ampSeq m := by
    have hterm_le : ∀ k, |rem k| ≤ (1 / 10 : ℝ) * ampSeq m * ((2 : ℝ)⁻¹) ^ (k + 1) := by
      intro k
      dsimp [rem]
      split_ifs with hkm
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ampSeq_pos m))) (by positivity)
      · dsimp [term]
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
            one_mul, one_mul, abs_of_pos (ampSeq_pos k),
            abs_of_nonneg (convTerm_nonneg_le_one hτ k).1]
        by_cases hlt : k < m
        · have hc := convTerm_lt_bound k m
          have hrat := sigmaSeq_ratio_le hlt
          have hsq : (sigmaSeq m / sigmaSeq k) ^ 2 ≤ ((10 : ℝ)⁻¹) ^ (4 * m + 2) := by
            calc (sigmaSeq m / sigmaSeq k) ^ 2
                ≤ (((10 : ℝ)⁻¹) ^ (2 * m + 1)) ^ 2 :=
                  pow_le_pow_left₀ (div_nonneg (le_of_lt (sigmaSeq_pos m))
                    (le_of_lt (sigmaSeq_pos k))) hrat 2
              _ = ((10 : ℝ)⁻¹) ^ (4 * m + 2) := by rw [← pow_mul]; ring_nf
          have hpow_le : 2 * ((10 : ℝ)⁻¹) ^ (4 * m + 2) ≤ (1 / 10 : ℝ) * ampSeq m := by
            unfold ampSeq
            have h1 : ((10 : ℝ)⁻¹) ^ (4 * m + 2) = ((10 : ℝ)⁻¹) ^ 2 * (((10 : ℝ)⁻¹) ^ 4) ^ m := by
              rw [← pow_mul]; ring_nf
            rw [h1]
            have h2 : (((10 : ℝ)⁻¹) ^ 4) ^ m ≤ ((2 : ℝ)⁻¹) ^ m :=
              pow_le_pow_left₀ (by positivity) (by norm_num) m
            have : ((2 : ℝ)⁻¹) ^ (m + 1) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ m := by ring
            rw [this]
            nlinarith
          have hconv : convTerm (sigmaSeq m ^ 2) k ≤ (1 / 10 : ℝ) * ampSeq m :=
            le_trans hc (le_trans (mul_le_mul_of_nonneg_left hsq (by norm_num)) hpow_le)
          calc ampSeq k * convTerm (sigmaSeq m ^ 2) k
              ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * ((1 / 10 : ℝ) * ampSeq m) :=
                mul_le_mul_of_nonneg_left hconv (by unfold ampSeq; positivity)
            _ = (1 / 10 : ℝ) * ampSeq m * ((2 : ℝ)⁻¹) ^ (k + 1) := by ring
        · have hgt : m < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkm)
          have hc := convTerm_gt_bound k m
          have hrat := sigmaSeq_ratio_le hgt
          have hpow_le : ((10 : ℝ)⁻¹) ^ (2 * k + 1) ≤ (1 / 10 : ℝ) * ampSeq m := by
            unfold ampSeq
            have hmk : 2 * m + 3 ≤ 2 * k + 1 := by omega
            have h1 : ((10 : ℝ)⁻¹) ^ (2 * k + 1) ≤ ((10 : ℝ)⁻¹) ^ (2 * m + 3) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk
            have h2 : ((10 : ℝ)⁻¹) ^ (2 * m + 3) =
                ((10 : ℝ)⁻¹) ^ 3 * (((10 : ℝ)⁻¹) ^ 2) ^ m := by
              rw [← pow_mul]; ring_nf
            have h3 : (((10 : ℝ)⁻¹) ^ 2) ^ m ≤ ((2 : ℝ)⁻¹) ^ m :=
              pow_le_pow_left₀ (by positivity) (by norm_num) m
            have h4 : ((2 : ℝ)⁻¹) ^ (m + 1) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ m := by ring
            have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ m := by positivity
            rw [h4]
            calc ((10 : ℝ)⁻¹) ^ (2 * k + 1)
                ≤ ((10 : ℝ)⁻¹) ^ (2 * m + 3) := h1
              _ = ((10 : ℝ)⁻¹) ^ 3 * (((10 : ℝ)⁻¹) ^ 2) ^ m := h2
              _ ≤ ((10 : ℝ)⁻¹) ^ 3 * ((2 : ℝ)⁻¹) ^ m :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ ≤ (1 / 10 : ℝ) * ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ m) := by nlinarith
          have hconv : convTerm (sigmaSeq m ^ 2) k ≤ (1 / 10 : ℝ) * ampSeq m :=
            le_trans hc (le_trans hrat hpow_le)
          calc ampSeq k * convTerm (sigmaSeq m ^ 2) k
              ≤ ((2 : ℝ)⁻¹) ^ (k + 1) * ((1 / 10 : ℝ) * ampSeq m) :=
                mul_le_mul_of_nonneg_left hconv (by unfold ampSeq; positivity)
            _ = (1 / 10 : ℝ) * ampSeq m * ((2 : ℝ)⁻¹) ^ (k + 1) := by ring
    calc |∑' k, rem k| = ‖∑' k, rem k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖rem k‖ := norm_tsum_le_tsum_norm hsum_rem.norm
      _ ≤ ∑' k, (1 / 10 : ℝ) * ampSeq m * ((2 : ℝ)⁻¹) ^ (k + 1) :=
          hsum_rem.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k)
            (summable_half_pow.mul_left _)
      _ = (1 / 10 : ℝ) * ampSeq m := by rw [tsum_mul_left, tsum_half_pow, mul_one]
  have hmain := convTerm_self m
  have hamp := le_of_lt (ampSeq_pos m)
  have hrem_ge : -((1 / 10 : ℝ) * ampSeq m) ≤ ∑' k, rem k := (abs_le.mp hrem_le).1
  nlinarith

/-! ### Section 3: Phragmén–Lindelöf comparison principle and evenness -/

lemma solution_even {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u) :
    ∀ x t : ℝ, t ∈ Set.Icc 0 T → u (-x) t = u x t := by
  obtain ⟨⟨M, hM⟩, hu_cont, hu0, ut, ux, uxx, hut_cont, hux_cont, huxx_cont,
          hut, hux, huxx, hpde⟩ := hsol
  -- Prove u x t ≤ u (-x) t for all (x, t) ∈ ℝ × [0, T]
  have hle : ∀ x t : ℝ, t ∈ Set.Icc 0 T → u x t ≤ u (-x) t := by
    intro x₀ t₀ ht₀
    by_contra hlt
    push Not at hlt
    set D : ℝ → ℝ → ℝ := fun x t => u x t - u (-x) t
    have hD_bd : ∀ x t, t ∈ Set.Icc 0 T → |D x t| ≤ 2 * |M| + 1 := by
      intro x t ht
      have h1 := hM x t ht
      have h2 := hM (-x) t ht
      have hMle : M ≤ |M| := le_abs_self M
      calc |u x t - u (-x) t| ≤ |u x t| + |u (-x) t| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ ≤ 2 * |M| + 1 := by linarith
    -- Choose ε > 0 small enough that D x₀ t₀ - ε * (3 * t₀ + x₀ ^ 2) > 0
    have hdenom : 0 < 3 * t₀ + x₀ ^ 2 + 1 := by
      have := ht₀.1; nlinarith [sq_nonneg x₀]
    set ε := (D x₀ t₀) / (2 * (3 * t₀ + x₀ ^ 2 + 1))
    have hD0_pos : 0 < D x₀ t₀ := sub_pos.mpr hlt
    have hε : 0 < ε := div_pos hD0_pos (by positivity)
    set H : ℝ × ℝ → ℝ := fun p => D p.1 p.2 - ε * (3 * p.2 + p.1 ^ 2)
    have hH0 : 0 < H (x₀, t₀) := by
      dsimp [H, ε]
      have hlt1 : 3 * t₀ + x₀ ^ 2 < 2 * (3 * t₀ + x₀ ^ 2 + 1) := by linarith
      have : D x₀ t₀ / (2 * (3 * t₀ + x₀ ^ 2 + 1)) * (3 * t₀ + x₀ ^ 2) < D x₀ t₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    -- Compact rectangle [-R, R] × [0, T] containing (x₀, t₀) and outside which H < 0
    set R := max (|x₀| + 1) (Real.sqrt ((2 * |M| + 2) / ε) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hR_x0 : x₀ ∈ Set.Icc (-R) R := by
      have : |x₀| ≤ R := le_trans (by linarith) (le_max_left _ _)
      exact abs_le.mp this
    have hH_neg_out : ∀ x t, t ∈ Set.Icc 0 T → R ≤ |x| → H (x, t) < 0 := by
      intro x t ht hxR
      have hsqR : Real.sqrt ((2 * |M| + 2) / ε) < |x| := by
        have := le_max_right (|x₀| + 1) (Real.sqrt ((2 * |M| + 2) / ε) + 1)
        linarith
      have hsq : (2 * |M| + 2) / ε < x ^ 2 := by
        have hpos : 0 ≤ (2 * |M| + 2) / ε := by positivity
        have := (Real.sqrt_lt' (abs_pos.mpr (by
          intro h0; rw [h0, abs_zero] at hxR; linarith))).mp hsqR
        rwa [sq_abs] at this
      have hmul : 2 * |M| + 2 < ε * x ^ 2 := by
        have := (div_lt_iff₀ hε).mp hsq; linarith
      have hDt : D x t ≤ 2 * |M| + 1 := (abs_le.mp (hD_bd x t ht)).2
      have ht0' : 0 ≤ 3 * t := by linarith [ht.1]
      dsimp [H]
      nlinarith
    -- Attain maximum of H on the compact box [-R, R] × [0, T]
    have hcomp : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T) :=
      isCompact_Icc.prod isCompact_Icc
    have hne : (Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T).Nonempty := ⟨(x₀, t₀), hR_x0, ht₀⟩
    have hH_cont : ContinuousOn H (Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T) := by
      have hsub : Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T :=
        Set.prod_mono (Set.subset_univ _) subset_rfl
      have hu1 := hu_cont.mono hsub
      have hu2 : ContinuousOn (fun p : ℝ × ℝ => u (-p.1) p.2)
          (Set.Icc (-R) R ×ˢ Set.Icc (0 : ℝ) T) := by
        refine hu_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn ?_
        intro p hp; exact ⟨trivial, hp.2⟩
      exact (hu1.sub hu2).sub
        (continuous_const.mul ((continuous_const.mul continuous_snd).add
          (continuous_fst.pow 2))).continuousOn
    obtain ⟨⟨x₁, t₁⟩, hmem₁, hmax₁⟩ := hcomp.exists_isMaxOn hne hH_cont
    have hH1_pos : 0 < H (x₁, t₁) := lt_of_lt_of_le hH0 (hmax₁ ⟨hR_x0, ht₀⟩)
    -- t₁ > 0 since H (x, 0) ≤ 0
    have ht₁_pos : 0 < t₁ := by
      by_contra h
      have ht₁_zero : t₁ = 0 := le_antisymm (not_lt.mp h) hmem₁.2.1
      subst ht₁_zero
      have hD0 : D x₁ 0 = 0 := by
        dsimp [D]; rw [hu0 x₁, hu0 (-x₁), u0Fun_even, sub_self]
      have : H (x₁, 0) ≤ 0 := by
        dsimp [H]; rw [hD0]; nlinarith [sq_nonneg x₁]
      linarith
    have ht₁_Ioc : t₁ ∈ Set.Ioc 0 T := ⟨ht₁_pos, hmem₁.2.2⟩
    -- Global spatial max of x ↦ H (x, t₁) at x₁
    have hmax_x : IsMaxOn (fun x => H (x, t₁)) Set.univ x₁ := by
      intro x _
      by_cases hx : |x| < R
      · exact hmax₁ ⟨abs_le.mp (le_of_lt hx), hmem₁.2⟩
      · exact le_of_lt (lt_trans (hH_neg_out x t₁ hmem₁.2 (not_lt.mp hx)) hH1_pos)
    -- Compute spatial derivatives at (x₁, t₁): H_x = 0, H_xx ≤ 0
    have hDx : ∀ x, HasDerivAt (fun y => H (y, t₁))
        (ux x t₁ + ux (-x) t₁ - 2 * ε * x) x := by
      intro x
      have h1 := hux x t₁ ht₁_Ioc
      have h2 : HasDerivAt (fun y : ℝ => u (-y) t₁) (-(ux (-x) t₁)) x := by
        have hcomp := (hux (-x) t₁ ht₁_Ioc).comp x (hasDerivAt_neg x)
        rw [mul_neg_one] at hcomp
        exact hcomp
      have h3 : HasDerivAt (fun y : ℝ => ε * (3 * t₁ + y ^ 2)) (2 * ε * x) x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          have := hasDerivAt_pow 2 x
          rwa [Nat.cast_ofNat, pow_one] at this
        have hadd := ((hasDerivAt_const x (3 * t₁)).add hsq).const_mul ε
        have hdeq : ε * (0 + 2 * x) = 2 * ε * x := by ring
        rw [hdeq] at hadd
        exact hadd
      have hsub := (h1.sub h2).sub h3
      have hdeq : ux x t₁ - -(ux (-x) t₁) - 2 * ε * x = ux x t₁ + ux (-x) t₁ - 2 * ε * x := by ring
      rw [hdeq] at hsub
      exact hsub
    have hDxx : HasDerivAt (fun y : ℝ => ux y t₁ + ux (-y) t₁ - 2 * ε * y)
        (uxx x₁ t₁ - uxx (-x₁) t₁ - 2 * ε) x₁ := by
      have h1 := huxx x₁ t₁ ht₁_Ioc
      have h2 : HasDerivAt (fun y : ℝ => ux (-y) t₁) (-(uxx (-x₁) t₁)) x₁ := by
        have hcomp := (huxx (-x₁) t₁ ht₁_Ioc).comp x₁ (hasDerivAt_neg x₁)
        rw [mul_neg_one] at hcomp
        exact hcomp
      have h3 : HasDerivAt (fun y : ℝ => 2 * ε * y) (2 * ε) x₁ := by
        have := (hasDerivAt_id x₁).const_mul (2 * ε)
        rwa [mul_one] at this
      have hsub := (h1.add h2).sub h3
      have hdeq : uxx x₁ t₁ + -(uxx (-x₁) t₁) - 2 * ε = uxx x₁ t₁ - uxx (-x₁) t₁ - 2 * ε := by ring
      rw [hdeq] at hsub
      exact hsub
    have hHx_zero : ux x₁ t₁ + ux (-x₁) t₁ - 2 * ε * x₁ = 0 :=
      (hmax_x.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hDx x₁)
    have hHxx_nonpos : uxx x₁ t₁ - uxx (-x₁) t₁ - 2 * ε ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hpos_ev : ∀ᶠ y in 𝓝[>] x₁, 0 < ux y t₁ + ux (-y) t₁ - 2 * ε * y := by
        have hslope := hDxx.tendsto_slope_zero_right
        have hev := hslope.eventually (lt_mem_nhds hpos)
        rw [eventually_nhdsWithin_iff] at hev ⊢
        rw [Metric.eventually_nhds_iff] at hev ⊢
        obtain ⟨δ, hδ, hδ_prop⟩ := hev
        refine ⟨δ, hδ, fun y hy hgt => ?_⟩
        have ht : y - x₁ ∈ Metric.ball 0 δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]; rwa [Real.dist_eq] at hy
        have hgt0 : 0 < y - x₁ := sub_pos.mpr hgt
        have hval := hδ_prop ht hgt0
        simp only [smul_eq_mul, add_sub_cancel, hHx_zero, sub_zero] at hval
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hgt0)).mp hval
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
      obtain ⟨δ, hδ, hδ_prop⟩ := hpos_ev
      let y₁ := x₁ + δ / 2
      have hlt_y : x₁ < y₁ := by dsimp [y₁]; linarith
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun y => H (y, t₁))
        (fun y => ux y t₁ + ux (-y) t₁ - 2 * ε * y) hlt_y
        (fun y _ => (hDx y).continuousAt.continuousWithinAt)
        (fun y _ => hDx y)
      have hξ_ball : dist ξ x₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        have : ξ < x₁ + δ / 2 := hξ.2
        linarith
      have hξ_pos := hδ_prop hξ_ball hξ.1
      have hH_gt : H (x₁, t₁) < H (y₁, t₁) := by
        rw [hmvt, div_pos_iff_of_pos_right (sub_pos.mpr hlt_y)] at hξ_pos
        linarith
      have hH_le : H (y₁, t₁) ≤ H (x₁, t₁) := hmax_x trivial
      linarith
    -- Compute time derivative at (x₁, t₁): H_t ≥ 0 (works for both t₁ < T and t₁ = T!)
    have hDt : HasDerivWithinAt (fun s => H (x₁, s))
        (ut x₁ t₁ - ut (-x₁) t₁ - 3 * ε) (Set.Ioc 0 T) t₁ := by
      have h1 := hut x₁ t₁ ht₁_Ioc
      have h2 := hut (-x₁) t₁ ht₁_Ioc
      have h3 : HasDerivWithinAt (fun s : ℝ => ε * (3 * s + x₁ ^ 2)) (3 * ε) (Set.Ioc 0 T) t₁ := by
        have hlin := ((((hasDerivAt_id t₁).const_mul (3 : ℝ)).add
          (hasDerivAt_const t₁ (x₁ ^ 2))).const_mul ε).hasDerivWithinAt (s := Set.Ioc 0 T)
        have hdeq : ε * (3 * 1 + 0) = 3 * ε := by ring
        rw [hdeq] at hlin
        exact hlin
      exact (h1.sub h2).sub h3
    have hHt_nonneg : 0 ≤ ut x₁ t₁ - ut (-x₁) t₁ - 3 * ε := by
      by_contra hneg
      push Not at hneg
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hDt
      have hmem_Ioo : Set.Ioo 0 t₁ ⊆ Set.Ioc 0 T \ {t₁} := fun s hs =>
        ⟨⟨hs.1, le_trans (le_of_lt hs.2) hmem₁.2.2⟩, ne_of_lt hs.2⟩
      have hlt_left : Tendsto (slope (fun s => H (x₁, s)) t₁) (𝓝[<] t₁)
          (𝓝 (ut x₁ t₁ - ut (-x₁) t₁ - 3 * ε)) := by
        refine hslope.mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
        exact hmem_Ioo hs
      have hev := (hlt_left.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT ht₁_pos)
      obtain ⟨s, hs_slope, hs_Ioo⟩ := hev.exists
      rw [slope_def_field] at hs_slope
      have hneg_denom : s - t₁ < 0 := sub_neg.mpr hs_Ioo.2
      have hH_gt : H (x₁, t₁) < H (x₁, s) := by
        have := (div_neg_iff.mp hs_slope).resolve_right (fun h => by linarith [h.2])
        linarith [this.1]
      have hH_le : H (x₁, s) ≤ H (x₁, t₁) :=
        hmax₁ ⟨hmem₁.1, ⟨le_of_lt hs_Ioo.1, le_trans (le_of_lt hs_Ioo.2) hmem₁.2.2⟩⟩
      linarith
    -- Combine with PDE and antitone fFun
    have hD1_pos : 0 < D x₁ t₁ := by
      have : 0 ≤ ε * (3 * t₁ + x₁ ^ 2) := mul_nonneg (le_of_lt hε) (by nlinarith [sq_nonneg x₁])
      dsimp [H] at hH1_pos; linarith
    have hu_gt : u (-x₁) t₁ < u x₁ t₁ := by dsimp [D] at hD1_pos; linarith
    have hf_le : fFun (u x₁ t₁) ≤ fFun (u (-x₁) t₁) := fFun_antitone (le_of_lt hu_gt)
    have hpde1 := hpde x₁ t₁ ht₁_Ioc
    have hpde2 := hpde (-x₁) t₁ ht₁_Ioc
    linarith
  intro x t ht
  exact le_antisymm (by simpa using hle (-x) t ht) (hle x t ht)

lemma solution_ux_zero {T : ℝ} {u ux : ℝ → ℝ → ℝ}
    (heven : ∀ x t : ℝ, t ∈ Set.Icc 0 T → u (-x) t = u x t)
    (hux : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => u y t) (ux x t) x)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : ux 0 t = 0 := by
  have h1 : HasDerivAt (fun y => u y t) (ux 0 t) 0 := hux 0 t ht
  have h2 : HasDerivAt (fun y => u (-y) t) (-(ux 0 t)) 0 := by
    have h0 : HasDerivAt (fun y => u y t) (ux 0 t) (-0) := by
      rw [neg_zero]; exact hux 0 t ht
    have hc := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [mul_neg_one] at hc
    exact hc
  have heq : (fun y : ℝ => u (-y) t) = fun y => u y t := by
    ext y; exact heven y t ⟨le_of_lt ht.1, ht.2⟩
  rw [heq] at h2
  have := h1.unique h2
  linarith

/-! ### Section 4: Heat-kernel derivatives, `C²` cutoff, and Duhamel formula -/

/-- Spatial derivative `∂_y K(τ, y)`. -/
noncomputable def heatKy (τ y : ℝ) : ℝ :=
  -(y / (2 * τ)) * heatK τ y

/-- Second spatial derivative `∂_{yy} K(τ, y) = ∂_τ K(τ, y)`. -/
noncomputable def heatKyy (τ y : ℝ) : ℝ :=
  (y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * heatK τ y

lemma heatKy_continuous (τ : ℝ) : Continuous (heatKy τ) :=
  ((continuous_id.div_const _).neg).mul (heatK_continuous τ)

lemma heatKyy_continuous (τ : ℝ) : Continuous (heatKyy τ) :=
  (((continuous_pow 2).div_const _).sub continuous_const).mul (heatK_continuous τ)

lemma hasDerivAt_heatK_y {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun z => heatK τ z) (heatKy τ y) y := by
  unfold heatK heatKy
  have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / (4 * τ)) (-(2 * y) / (4 * τ)) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      have := hasDerivAt_pow 2 y
      rwa [Nat.cast_ofNat, pow_one] at this
    exact (hsq.neg).div_const (4 * τ)
  have h2 := (h1.exp).const_mul (Real.sqrt (4 * Real.pi * τ))⁻¹
  have hdeq : (Real.sqrt (4 * Real.pi * τ))⁻¹ *
      (Real.exp (-y ^ 2 / (4 * τ)) * (-(2 * y) / (4 * τ))) =
      -(y / (2 * τ)) * ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * τ))) := by
    field_simp [ne_of_gt hτ]; ring
  rw [hdeq] at h2
  exact h2

lemma hasDerivAt_heatKy_y {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun z => heatKy τ z) (heatKyy τ y) y := by
  unfold heatKy heatKyy
  have h1 : HasDerivAt (fun z : ℝ => -(z / (2 * τ))) (-(1 / (2 * τ))) y :=
    ((hasDerivAt_id y).div_const (2 * τ)).neg
  have h2 := h1.mul (hasDerivAt_heatK_y hτ y)
  have hdeq : -(1 / (2 * τ)) * heatK τ y + -(y / (2 * τ)) * heatKy τ y =
      (y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * heatK τ y := by
    unfold heatKy; field_simp [ne_of_gt hτ]; ring
  rw [hdeq] at h2
  exact h2

lemma hasDerivAt_heatK_tau {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun s => heatK s y) (heatKyy τ y) τ := by
  unfold heatK heatKyy
  have hpi : 0 < 4 * Real.pi * τ := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * τ) := Real.sqrt_pos.mpr hpi
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) τ := by
    have := (hasDerivAt_id τ).const_mul (4 * Real.pi)
    rwa [mul_one] at this
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (4 * Real.pi * s))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * τ))) τ :=
    hlin.sqrt (ne_of_gt hpi)
  have hinv : HasDerivAt (fun s : ℝ => (Real.sqrt (4 * Real.pi * s))⁻¹)
      (-(4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * τ))) /
        (Real.sqrt (4 * Real.pi * τ)) ^ 2) τ :=
    hsqrt.inv (ne_of_gt hsqrt_pos)
  have harg : HasDerivAt (fun s : ℝ => -y ^ 2 / (4 * s))
      (-(-y ^ 2 * 4) / (4 * τ) ^ 2) τ := by
    have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 τ := by
      have := (hasDerivAt_id τ).const_mul (4 : ℝ)
      rwa [mul_one] at this
    have hdiv := (hasDerivAt_const τ (-y ^ 2)).div h4 (by positivity)
    have hzero : 0 * (4 * τ) - -y ^ 2 * 4 = -(-y ^ 2 * 4) := by ring
    rwa [hzero] at hdiv
  have hexp := harg.exp
  have hmul := hinv.mul hexp
  have hdeq : -(4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * τ))) /
        (Real.sqrt (4 * Real.pi * τ)) ^ 2 * Real.exp (-y ^ 2 / (4 * τ)) +
      (Real.sqrt (4 * Real.pi * τ))⁻¹ *
        (Real.exp (-y ^ 2 / (4 * τ)) * (-(-y ^ 2 * 4) / (4 * τ) ^ 2)) =
      (y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * τ))) := by
    rw [Real.sq_sqrt (le_of_lt hpi)]
    have hpi_ne : (4 * Real.pi * τ) ≠ 0 := ne_of_gt hpi
    have hsq_ne : Real.sqrt (4 * Real.pi * τ) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [ne_of_gt hτ, hpi_ne, hsq_ne, ne_of_gt Real.pi_pos]
    ring
  rw [hdeq] at hmul
  exact hmul

/-- Elementary bound `|z| * exp(-z²/2) ≤ 1` for all `z : ℝ`. -/
lemma abs_mul_exp_neg_half_sq_le_one (z : ℝ) : |z| * Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
  have h1 : 1 + z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (z ^ 2 / 2)
  have h2 : |z| ≤ 1 + z ^ 2 / 2 := by
    have := sq_nonneg (|z| - 1)
    rw [sub_sq, sq_abs] at this
    linarith
  have h3 : |z| ≤ Real.exp (z ^ 2 / 2) := le_trans h2 h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h3

lemma heatKy_abs_le_heatK2 {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    |heatKy τ y| ≤ (Real.sqrt 2 / Real.sqrt τ) * heatK (2 * τ) y := by
  unfold heatKy heatK
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * τ),
      abs_of_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _))]
  have hsplit : Real.exp (-y ^ 2 / (4 * τ)) =
      Real.exp (-((y / (2 * Real.sqrt τ)) ^ 2 / 2)) * Real.exp (-y ^ 2 / (4 * (2 * τ))) := by
    rw [← Real.exp_add]; congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hτ)]
    field_simp [ne_of_gt hτ]; ring
  rw [hsplit]
  have hbd := abs_mul_exp_neg_half_sq_le_one (y / (2 * Real.sqrt τ))
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt τ)] at hbd
  have hsq2 : Real.sqrt (4 * Real.pi * (2 * τ)) =
      Real.sqrt 2 * Real.sqrt (4 * Real.pi * τ) := by
    rw [show 4 * Real.pi * (2 * τ) = 2 * (4 * Real.pi * τ) by ring,
        Real.sqrt_mul (by norm_num)]
  rw [hsq2, mul_inv]
  have hcoef : |y| / (2 * τ) * Real.exp (-((y / (2 * Real.sqrt τ)) ^ 2 / 2)) ≤
      1 / Real.sqrt τ := by
    have : |y| / (2 * τ) = (1 / Real.sqrt τ) * (|y| / (2 * Real.sqrt τ)) := by
      have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt (le_of_lt hτ)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hτ), ne_of_gt hτ]
      rw [hsq]
    rw [this, mul_assoc]
    calc (1 / Real.sqrt τ) *
          (|y| / (2 * Real.sqrt τ) * Real.exp (-((y / (2 * Real.sqrt τ)) ^ 2 / 2)))
        ≤ (1 / Real.sqrt τ) * 1 :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 / Real.sqrt τ := mul_one _
  have hpos1 : 0 ≤ (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * (2 * τ))) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos1
  have hsimp_rhs : (1 / Real.sqrt τ) *
      ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * (2 * τ)))) =
      Real.sqrt 2 / Real.sqrt τ *
        ((Real.sqrt 2)⁻¹ * (Real.sqrt (4 * Real.pi * τ))⁻¹ *
          Real.exp (-y ^ 2 / (4 * (2 * τ)))) := by
    have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs2, ne_of_gt (Real.sqrt_pos.mpr hτ)]
  rw [← hsimp_rhs]
  calc |y| / (2 * τ) * ((Real.sqrt (4 * Real.pi * τ))⁻¹ *
          (Real.exp (-((y / (2 * Real.sqrt τ)) ^ 2 / 2)) *
            Real.exp (-y ^ 2 / (4 * (2 * τ)))))
      = (|y| / (2 * τ) * Real.exp (-((y / (2 * Real.sqrt τ)) ^ 2 / 2))) *
          ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * (2 * τ)))) := by ring
    _ ≤ (1 / Real.sqrt τ) *
          ((Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * (2 * τ)))) := hmul

lemma integrable_abs_heatKy {τ : ℝ} (hτ : 0 < τ) : Integrable (fun y => |heatKy τ y|) :=
  ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul (Real.sqrt 2 / Real.sqrt τ)).mono'
    (heatKy_continuous τ).abs.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]; exact heatKy_abs_le_heatK2 hτ y)

lemma integral_abs_heatKy_le {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : ℝ, |heatKy τ y| ≤ 2 / Real.sqrt τ := by
  have hint_rhs : Integrable (fun y => (Real.sqrt 2 / Real.sqrt τ) * heatK (2 * τ) y) :=
    (integrable_heatK (by positivity)).const_mul _
  calc ∫ y : ℝ, |heatKy τ y|
      ≤ ∫ y : ℝ, (Real.sqrt 2 / Real.sqrt τ) * heatK (2 * τ) y :=
        integral_mono (integrable_abs_heatKy hτ) hint_rhs (heatKy_abs_le_heatK2 hτ)
    _ = (Real.sqrt 2 / Real.sqrt τ) * ∫ y : ℝ, heatK (2 * τ) y := integral_const_mul _ _
    _ = Real.sqrt 2 / Real.sqrt τ := by rw [integral_heatK (by positivity), mul_one]
    _ ≤ 2 / Real.sqrt τ := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg τ)
        rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Helper to glue `HasDerivAt` across a split `if z ≤ a then g₁ z else g₂ z`. -/
lemma hasDerivAt_ite_le {g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (h1 : HasDerivAt g₁ d a) (h2 : HasDerivAt g₂ d a) (heq : g₁ a = g₂ a) :
    HasDerivAt (fun z => if z ≤ a then g₁ z else g₂ z) d a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hs1 := hasDerivAt_iff_tendsto_slope.mp h1
  have hs2 := hasDerivAt_iff_tendsto_slope.mp h2
  have hle : Tendsto (slope (fun z => if z ≤ a then g₁ z else g₂ z) a) (𝓝[<] a) (𝓝 d) := by
    have hm : Tendsto (slope g₁ a) (𝓝[<] a) (𝓝 d) :=
      hs1.mono_left (nhdsWithin_mono a (fun z hz => ne_of_lt hz))
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Set.mem_Iio] at hz
    simp only [slope_def_field, if_pos (le_of_lt hz), if_pos le_rfl]
  have hgt : Tendsto (slope (fun z => if z ≤ a then g₁ z else g₂ z) a) (𝓝[>] a) (𝓝 d) := by
    have hm : Tendsto (slope g₂ a) (𝓝[>] a) (𝓝 d) :=
      hs2.mono_left (nhdsWithin_mono a (fun z hz => ne_of_gt hz))
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Set.mem_Ioi] at hz
    simp only [slope_def_field, if_neg (not_le.mpr hz), if_pos le_rfl, heq]
  have hunion : (Set.Iio a ∪ Set.Ioi a : Set ℝ) = {a}ᶜ := by
    ext z
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [← hunion, nhdsWithin_union]
  exact hle.sup hgt

/-- Quintic Hermite step polynomial `p(r) = 1 - 10r³ + 15r⁴ - 6r⁵`. -/
def hermP (r : ℝ) : ℝ := 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5
def hermP' (r : ℝ) : ℝ := -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4
def hermP'' (r : ℝ) : ℝ := -60 * r + 180 * r ^ 2 - 120 * r ^ 3

lemma hasDerivAt_hermP (r : ℝ) : HasDerivAt hermP (hermP' r) r := by
  unfold hermP hermP'
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h5 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * r ^ 4) r := by
    simpa using hasDerivAt_pow 5 r
  have h := (((hasDerivAt_const r (1 : ℝ)).sub (h3.const_mul 10)).add
    (h4.const_mul 15)).sub (h5.const_mul 6)
  have hdeq : 0 - 10 * (3 * r ^ 2) + 15 * (4 * r ^ 3) - 6 * (5 * r ^ 4) =
      -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4 := by ring
  rw [hdeq] at h
  exact h

lemma hasDerivAt_hermP' (r : ℝ) : HasDerivAt hermP' (hermP'' r) r := by
  unfold hermP' hermP''
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
    have := hasDerivAt_pow 2 r; rwa [Nat.cast_ofNat, pow_one] at this
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have h := ((h2.const_mul (-30 : ℝ)).add (h3.const_mul 60)).sub (h4.const_mul 30)
  have hdeq : -30 * (2 * r) + 60 * (3 * r ^ 2) - 30 * (4 * r ^ 3) =
      -60 * r + 180 * r ^ 2 - 120 * r ^ 3 := by ring
  rw [hdeq] at h
  exact h

/-- Explicit `C²` bump equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
noncomputable def cutoff (z : ℝ) : ℝ :=
  if z ≤ -2 then 0
  else if z ≤ -1 then hermP (-z - 1)
  else if z ≤ 1 then 1
  else if z ≤ 2 then hermP (z - 1)
  else 0

noncomputable def cutoff' (z : ℝ) : ℝ :=
  if z ≤ -2 then 0
  else if z ≤ -1 then -hermP' (-z - 1)
  else if z ≤ 1 then 0
  else if z ≤ 2 then hermP' (z - 1)
  else 0

noncomputable def cutoff'' (z : ℝ) : ℝ :=
  if z ≤ -2 then 0
  else if z ≤ -1 then hermP'' (-z - 1)
  else if z ≤ 1 then 0
  else if z ≤ 2 then hermP'' (z - 1)
  else 0

lemma cutoff_bounds (z : ℝ) : 0 ≤ cutoff z ∧ cutoff z ≤ 1 := by
  unfold cutoff hermP
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, zero_le_one⟩
  · have hr0 : 0 ≤ -z - 1 := by linarith
    have hr1 : -z - 1 ≤ 1 := by linarith
    set r := -z - 1
    have hp0 : 0 ≤ 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 := by
      have : 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 =
          (1 - r) ^ 3 * (1 + 3 * r + 6 * r ^ 2) := by ring
      rw [this]; nlinarith [pow_nonneg (sub_nonneg.mpr hr1) 3, sq_nonneg r]
    have hp1 : 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 ≤ 1 := by
      have : 1 - (1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5) =
          r ^ 3 * (1 + 3 * (1 - r) + 6 * (1 - r) ^ 2) := by ring
      have hnn : 0 ≤ r ^ 3 * (1 + 3 * (1 - r) + 6 * (1 - r) ^ 2) := by
        nlinarith [pow_nonneg hr0 3, sq_nonneg (1 - r)]
      linarith
    exact ⟨hp0, hp1⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hr0 : 0 ≤ z - 1 := by linarith
    have hr1 : z - 1 ≤ 1 := by linarith
    set r := z - 1
    have hp0 : 0 ≤ 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 := by
      have : 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 =
          (1 - r) ^ 3 * (1 + 3 * r + 6 * r ^ 2) := by ring
      rw [this]; nlinarith [pow_nonneg (sub_nonneg.mpr hr1) 3, sq_nonneg r]
    have hp1 : 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5 ≤ 1 := by
      have : 1 - (1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5) =
          r ^ 3 * (1 + 3 * (1 - r) + 6 * (1 - r) ^ 2) := by ring
      have hnn : 0 ≤ r ^ 3 * (1 + 3 * (1 - r) + 6 * (1 - r) ^ 2) := by
        nlinarith [pow_nonneg hr0 3, sq_nonneg (1 - r)]
      linarith
    exact ⟨hp0, hp1⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma abs_cutoff'_le (z : ℝ) : |cutoff' z| ≤ 2 := by
  unfold cutoff' hermP'
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hr0 : 0 ≤ -z - 1 := by linarith
    have hr1 : -z - 1 ≤ 1 := by linarith
    set r := -z - 1
    have hfac : -(-30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4) = 30 * (r * (1 - r)) ^ 2 := by ring
    rw [hfac]
    have hprod : 0 ≤ r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 := by
      constructor
      · nlinarith
      · nlinarith [sq_nonneg (r - 1 / 2)]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (r * (1 - r))]
  · norm_num
  · have hr0 : 0 ≤ z - 1 := by linarith
    have hr1 : z - 1 ≤ 1 := by linarith
    set r := z - 1
    have hfac : -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4 = -(30 * (r * (1 - r)) ^ 2) := by ring
    rw [hfac, abs_neg, abs_of_nonneg (by positivity)]
    have hprod : 0 ≤ r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 := by
      constructor
      · nlinarith
      · nlinarith [sq_nonneg (r - 1 / 2)]
    nlinarith [sq_nonneg (r * (1 - r))]
  · norm_num

lemma abs_cutoff''_le (z : ℝ) : |cutoff'' z| ≤ 15 := by
  unfold cutoff'' hermP''
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hr0 : 0 ≤ -z - 1 := by linarith
    have hr1 : -z - 1 ≤ 1 := by linarith
    set r := -z - 1
    have hfac : -60 * r + 180 * r ^ 2 - 120 * r ^ 3 = -60 * (r * (1 - r)) * (1 - 2 * r) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
    have hprod : 0 ≤ r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 := by
      constructor
      · nlinarith
      · nlinarith [sq_nonneg (r - 1 / 2)]
    rw [abs_of_nonneg hprod.1]
    have h2r : |1 - 2 * r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · norm_num
  · have hr0 : 0 ≤ z - 1 := by linarith
    have hr1 : z - 1 ≤ 1 := by linarith
    set r := z - 1
    have hfac : -60 * r + 180 * r ^ 2 - 120 * r ^ 3 = -60 * (r * (1 - r)) * (1 - 2 * r) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
    have hprod : 0 ≤ r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 := by
      constructor
      · nlinarith
      · nlinarith [sq_nonneg (r - 1 / 2)]
    rw [abs_of_nonneg hprod.1]
    have h2r : |1 - 2 * r| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · norm_num

lemma hasDerivAt_cutoff (z : ℝ) : HasDerivAt cutoff (cutoff' z) z := by
  have hd_left : ∀ x, HasDerivAt (fun t => hermP (-t - 1)) (-hermP' (-x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => -t - 1) (-1) x := by
      have := (hasDerivAt_neg x).sub (hasDerivAt_const x (1 : ℝ))
      rwa [sub_zero] at this
    have hc := (hasDerivAt_hermP (-x - 1)).comp x hlin
    rwa [mul_neg_one] at hc
  have hd_right : ∀ x, HasDerivAt (fun t => hermP (t - 1)) (hermP' (x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      have := (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
      rwa [sub_zero] at this
    have hc := (hasDerivAt_hermP (x - 1)).comp x hlin
    rwa [mul_one] at hc
  by_cases h1 : z < -2
  · have hc' : cutoff' z = 0 := by simp [cutoff', le_of_lt h1]
    rw [hc']
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with t ht
    rw [Set.mem_Iio] at ht
    simp [cutoff, le_of_lt ht]
  · by_cases heq1 : z = -2
    · subst heq1
      have hdl : HasDerivAt (fun t => hermP (-t - 1)) 0 (-2) := by
        have h := hd_left (-2)
        have hdeq : -hermP' (-(-2 : ℝ) - 1) = 0 := by norm_num [hermP']
        rw [hdeq] at h; exact h
      have hgl := hasDerivAt_ite_le (a := -2) (d := 0) (hasDerivAt_const (-2) 0)
        hdl (by norm_num [hermP])
      have hc' : cutoff' (-2) = 0 := by simp [cutoff']
      rw [hc']
      refine hgl.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with t ht
      rw [Set.mem_Iio] at ht
      unfold cutoff
      by_cases hlt : t ≤ -2
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht)]
    · have hgt1 : -2 < z := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm heq1)
      by_cases h2 : z < -1
      · have hc' : cutoff' z = -hermP' (-z - 1) := by
          simp [cutoff', not_le.mpr hgt1, le_of_lt h2]
        rw [hc']
        refine (hd_left z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt1 h2] with t ht
        simp [cutoff, not_le.mpr ht.1, le_of_lt ht.2]
      · by_cases heq2 : z = -1
        · subst heq2
          have hdl : HasDerivAt (fun t => hermP (-t - 1)) 0 (-1) := by
            have h := hd_left (-1)
            have hdeq : -hermP' (-(-1 : ℝ) - 1) = 0 := by norm_num [hermP']
            rw [hdeq] at h; exact h
          have hgl := hasDerivAt_ite_le (a := -1) (d := 0)
            hdl (hasDerivAt_const (-1) 1) (by norm_num [hermP])
          have hc' : cutoff' (-1) = 0 := by norm_num [cutoff', hermP']
          rw [hc']
          refine hgl.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num)
            (show (-1 : ℝ) < 1 by norm_num)] with t ht
          unfold cutoff
          rw [if_neg (not_le.mpr ht.1)]
          by_cases hlt : t ≤ -1
          · rw [if_pos hlt, if_pos hlt]
          · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
        · have hgt2 : -1 < z := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm heq2)
          by_cases h3 : z < 1
          · have hc' : cutoff' z = 0 := by
              simp [cutoff', not_le.mpr (by linarith : (-2 : ℝ) < z),
                not_le.mpr hgt2, le_of_lt h3]
            rw [hc']
            refine (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hgt2 h3] with t ht
            simp [cutoff, not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
              not_le.mpr ht.1, le_of_lt ht.2]
          · by_cases heq3 : z = 1
            · subst heq3
              have hdr : HasDerivAt (fun t => hermP (t - 1)) 0 1 := by
                have h := hd_right 1
                have hdeq : hermP' ((1 : ℝ) - 1) = 0 := by norm_num [hermP']
                rw [hdeq] at h; exact h
              have hgl := hasDerivAt_ite_le (a := 1) (d := 0) (hasDerivAt_const 1 1)
                hdr (by norm_num [hermP])
              have hc' : cutoff' 1 = 0 := by norm_num [cutoff']
              rw [hc']
              refine hgl.congr_of_eventuallyEq ?_
              filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 1 by norm_num)
                (show (1 : ℝ) < 2 by norm_num)] with t ht
              unfold cutoff
              rw [if_neg (not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t)),
                  if_neg (not_le.mpr ht.1)]
              by_cases hlt : t ≤ 1
              · rw [if_pos hlt, if_pos hlt]
              · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
            · have hgt3 : 1 < z := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm heq3)
              by_cases h4 : z < 2
              · have hc' : cutoff' z = hermP' (z - 1) := by
                  simp [cutoff', not_le.mpr (by linarith : (-2 : ℝ) < z),
                    not_le.mpr (by linarith : (-1 : ℝ) < z), not_le.mpr hgt3, le_of_lt h4]
                rw [hc']
                refine (hd_right z).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds hgt3 h4] with t ht
                simp [cutoff, not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
                  not_le.mpr (by linarith [ht.1] : (-1 : ℝ) < t),
                  not_le.mpr ht.1, le_of_lt ht.2]
              · by_cases heq4 : z = 2
                · subst heq4
                  have hdr : HasDerivAt (fun t => hermP (t - 1)) 0 2 := by
                    have h := hd_right 2
                    have hdeq : hermP' ((2 : ℝ) - 1) = 0 := by norm_num [hermP']
                    rw [hdeq] at h; exact h
                  have hgl := hasDerivAt_ite_le (a := 2) (d := 0)
                    hdr (hasDerivAt_const 2 0) (by norm_num [hermP])
                  have hc' : cutoff' 2 = 0 := by norm_num [cutoff', hermP']
                  rw [hc']
                  refine hgl.congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
                  rw [Set.mem_Ioi] at ht
                  unfold cutoff
                  rw [if_neg (not_le.mpr (by linarith : (-2 : ℝ) < t)),
                      if_neg (not_le.mpr (by linarith : (-1 : ℝ) < t)),
                      if_neg (not_le.mpr ht)]
                · have hgt4 : 2 < z := lt_of_le_of_ne (not_lt.mp h4) (Ne.symm heq4)
                  have hc' : cutoff' z = 0 := by
                    simp [cutoff', not_le.mpr (by linarith : (-2 : ℝ) < z),
                      not_le.mpr (by linarith : (-1 : ℝ) < z),
                      not_le.mpr (by linarith : (1 : ℝ) < z), not_le.mpr hgt4]
                  rw [hc']
                  refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds hgt4] with t ht
                  rw [Set.mem_Ioi] at ht
                  simp [cutoff, not_le.mpr (by linarith : (-2 : ℝ) < t),
                    not_le.mpr (by linarith : (-1 : ℝ) < t),
                    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr ht]

lemma hasDerivAt_cutoff' (z : ℝ) : HasDerivAt cutoff' (cutoff'' z) z := by
  have hd_left : ∀ x, HasDerivAt (fun t => -hermP' (-t - 1)) (hermP'' (-x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => -t - 1) (-1) x := by
      have := (hasDerivAt_neg x).sub (hasDerivAt_const x (1 : ℝ))
      rwa [sub_zero] at this
    have hc := ((hasDerivAt_hermP' (-x - 1)).comp x hlin).neg
    have hdeq : -(hermP'' (-x - 1) * -1) = hermP'' (-x - 1) := by ring
    rw [hdeq] at hc
    exact hc
  have hd_right : ∀ x, HasDerivAt (fun t => hermP' (t - 1)) (hermP'' (x - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      have := (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
      rwa [sub_zero] at this
    have hc := (hasDerivAt_hermP' (x - 1)).comp x hlin
    rwa [mul_one] at hc
  by_cases h1 : z < -2
  · have hc'' : cutoff'' z = 0 := by simp [cutoff'', le_of_lt h1]
    rw [hc'']
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with t ht
    rw [Set.mem_Iio] at ht
    simp [cutoff', le_of_lt ht]
  · by_cases heq1 : z = -2
    · subst heq1
      have hdl : HasDerivAt (fun t => -hermP' (-t - 1)) 0 (-2) := by
        have h := hd_left (-2)
        have hdeq : hermP'' (-(-2 : ℝ) - 1) = 0 := by norm_num [hermP'']
        rw [hdeq] at h; exact h
      have hgl := hasDerivAt_ite_le (a := -2) (d := 0) (hasDerivAt_const (-2) 0)
        hdl (by norm_num [hermP'])
      have hc'' : cutoff'' (-2) = 0 := by simp [cutoff'']
      rw [hc'']
      refine hgl.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with t ht
      rw [Set.mem_Iio] at ht
      unfold cutoff'
      by_cases hlt : t ≤ -2
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht)]
    · have hgt1 : -2 < z := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm heq1)
      by_cases h2 : z < -1
      · have hc'' : cutoff'' z = hermP'' (-z - 1) := by
          simp [cutoff'', not_le.mpr hgt1, le_of_lt h2]
        rw [hc'']
        refine (hd_left z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt1 h2] with t ht
        simp [cutoff', not_le.mpr ht.1, le_of_lt ht.2]
      · by_cases heq2 : z = -1
        · subst heq2
          have hdl : HasDerivAt (fun t => -hermP' (-t - 1)) 0 (-1) := by
            have h := hd_left (-1)
            have hdeq : hermP'' (-(-1 : ℝ) - 1) = 0 := by norm_num [hermP'']
            rw [hdeq] at h; exact h
          have hgl := hasDerivAt_ite_le (a := -1) (d := 0)
            hdl (hasDerivAt_const (-1) 0) (by norm_num [hermP'])
          have hc'' : cutoff'' (-1) = 0 := by norm_num [cutoff'', hermP'']
          rw [hc'']
          refine hgl.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num)
            (show (-1 : ℝ) < 1 by norm_num)] with t ht
          unfold cutoff'
          rw [if_neg (not_le.mpr ht.1)]
          by_cases hlt : t ≤ -1
          · rw [if_pos hlt, if_pos hlt]
          · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
        · have hgt2 : -1 < z := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm heq2)
          by_cases h3 : z < 1
          · have hc'' : cutoff'' z = 0 := by
              simp [cutoff'', not_le.mpr (by linarith : (-2 : ℝ) < z),
                not_le.mpr hgt2, le_of_lt h3]
            rw [hc'']
            refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hgt2 h3] with t ht
            simp [cutoff', not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
              not_le.mpr ht.1, le_of_lt ht.2]
          · by_cases heq3 : z = 1
            · subst heq3
              have hdr : HasDerivAt (fun t => hermP' (t - 1)) 0 1 := by
                have h := hd_right 1
                have hdeq : hermP'' ((1 : ℝ) - 1) = 0 := by norm_num [hermP'']
                rw [hdeq] at h; exact h
              have hgl := hasDerivAt_ite_le (a := 1) (d := 0) (hasDerivAt_const 1 0)
                hdr (by norm_num [hermP'])
              have hc'' : cutoff'' 1 = 0 := by norm_num [cutoff'']
              rw [hc'']
              refine hgl.congr_of_eventuallyEq ?_
              filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 1 by norm_num)
                (show (1 : ℝ) < 2 by norm_num)] with t ht
              unfold cutoff'
              rw [if_neg (not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t)),
                  if_neg (not_le.mpr ht.1)]
              by_cases hlt : t ≤ 1
              · rw [if_pos hlt, if_pos hlt]
              · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
            · have hgt3 : 1 < z := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm heq3)
              by_cases h4 : z < 2
              · have hc'' : cutoff'' z = hermP'' (z - 1) := by
                  simp [cutoff'', not_le.mpr (by linarith : (-2 : ℝ) < z),
                    not_le.mpr (by linarith : (-1 : ℝ) < z), not_le.mpr hgt3, le_of_lt h4]
                rw [hc'']
                refine (hd_right z).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds hgt3 h4] with t ht
                simp [cutoff', not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
                  not_le.mpr (by linarith [ht.1] : (-1 : ℝ) < t),
                  not_le.mpr ht.1, le_of_lt ht.2]
              · by_cases heq4 : z = 2
                · subst heq4
                  have hdr : HasDerivAt (fun t => hermP' (t - 1)) 0 2 := by
                    have h := hd_right 2
                    have hdeq : hermP'' ((2 : ℝ) - 1) = 0 := by norm_num [hermP'']
                    rw [hdeq] at h; exact h
                  have hgl := hasDerivAt_ite_le (a := 2) (d := 0)
                    hdr (hasDerivAt_const 2 0) (by norm_num [hermP'])
                  have hc'' : cutoff'' 2 = 0 := by norm_num [cutoff'', hermP'']
                  rw [hc'']
                  refine hgl.congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
                  rw [Set.mem_Ioi] at ht
                  unfold cutoff'
                  rw [if_neg (not_le.mpr (by linarith : (-2 : ℝ) < t)),
                      if_neg (not_le.mpr (by linarith : (-1 : ℝ) < t)),
                      if_neg (not_le.mpr ht)]
                · have hgt4 : 2 < z := lt_of_le_of_ne (not_lt.mp h4) (Ne.symm heq4)
                  have hc'' : cutoff'' z = 0 := by
                    simp [cutoff'', not_le.mpr (by linarith : (-2 : ℝ) < z),
                      not_le.mpr (by linarith : (-1 : ℝ) < z),
                      not_le.mpr (by linarith : (1 : ℝ) < z), not_le.mpr hgt4]
                  rw [hc'']
                  refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds hgt4] with t ht
                  rw [Set.mem_Ioi] at ht
                  simp [cutoff', not_le.mpr (by linarith : (-2 : ℝ) < t),
                    not_le.mpr (by linarith : (-1 : ℝ) < t),
                    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr ht]

lemma cutoff_continuous : Continuous cutoff :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_cutoff z).continuousAt

lemma cutoff'_continuous : Continuous cutoff' :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_cutoff' z).continuousAt

lemma cutoff''_continuous : Continuous cutoff'' := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc_l : Continuous (fun t => hermP'' (-t - 1)) := by
    unfold hermP''; fun_prop
  have hc_r : Continuous (fun t => hermP'' (t - 1)) := by
    unfold hermP''; fun_prop
  -- Check continuity at every point via piecewise agreement at -2, -1, 1, 2
  have glue : ∀ {g₁ g₂ : ℝ → ℝ} {a : ℝ}, ContinuousAt g₁ a → ContinuousAt g₂ a →
      g₁ a = g₂ a → ContinuousAt (fun t => if t ≤ a then g₁ t else g₂ t) a := by
    intro g₁ g₂ a h1 h2 heq
    rw [ContinuousAt, if_pos le_rfl]
    have hlt : Tendsto (fun t => if t ≤ a then g₁ t else g₂ t) (𝓝[≤] a) (𝓝 (g₁ a)) :=
      (h1.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            rw [Set.mem_Iic] at ht; rw [if_pos ht])
    have hgt : Tendsto (fun t => if t ≤ a then g₁ t else g₂ t) (𝓝[>] a) (𝓝 (g₁ a)) := by
      rw [heq]
      exact (h2.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            rw [Set.mem_Ioi] at ht; rw [if_neg (not_le.mpr ht)])
    have hu : (Set.Iic a ∪ Set.Ioi a : Set ℝ) = Set.univ := Set.Iic_union_Ioi
    rw [← nhdsWithin_univ, ← hu, nhdsWithin_union]
    exact hlt.sup hgt
  by_cases h1 : z < -2
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h1] with t ht
    rw [Set.mem_Iio] at ht; simp [cutoff'', le_of_lt ht]
  · by_cases heq1 : z = -2
    · subst heq1
      refine (glue (continuousAt_const (y := (0 : ℝ))) hc_l.continuousAt
        (by norm_num [hermP''])).congr ?_
      filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with t ht
      rw [Set.mem_Iio] at ht
      unfold cutoff''
      by_cases hlt : t ≤ -2
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht)]
    · have hgt1 : -2 < z := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm heq1)
      by_cases h2 : z < -1
      · refine hc_l.continuousAt.congr ?_
        filter_upwards [Ioo_mem_nhds hgt1 h2] with t ht
        simp [cutoff'', not_le.mpr ht.1, le_of_lt ht.2]
      · by_cases heq2 : z = -1
        · subst heq2
          refine (glue hc_l.continuousAt (continuousAt_const (y := (0 : ℝ)))
            (by norm_num [hermP''])).congr ?_
          filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num)
            (show (-1 : ℝ) < 1 by norm_num)] with t ht
          unfold cutoff''; rw [if_neg (not_le.mpr ht.1)]
          by_cases hlt : t ≤ -1
          · rw [if_pos hlt, if_pos hlt]
          · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
        · have hgt2 : -1 < z := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm heq2)
          by_cases h3 : z < 1
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [Ioo_mem_nhds hgt2 h3] with t ht
            simp [cutoff'', not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
              not_le.mpr ht.1, le_of_lt ht.2]
          · by_cases heq3 : z = 1
            · subst heq3
              refine (glue (continuousAt_const (y := (0 : ℝ))) hc_r.continuousAt
                (by norm_num [hermP''])).congr ?_
              filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 1 by norm_num)
                (show (1 : ℝ) < 2 by norm_num)] with t ht
              unfold cutoff''
              rw [if_neg (not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t)),
                  if_neg (not_le.mpr ht.1)]
              by_cases hlt : t ≤ 1
              · rw [if_pos hlt, if_pos hlt]
              · rw [if_neg hlt, if_neg hlt, if_pos (le_of_lt ht.2)]
            · have hgt3 : 1 < z := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm heq3)
              by_cases h4 : z < 2
              · refine hc_r.continuousAt.congr ?_
                filter_upwards [Ioo_mem_nhds hgt3 h4] with t ht
                simp [cutoff'', not_le.mpr (by linarith [ht.1] : (-2 : ℝ) < t),
                  not_le.mpr (by linarith [ht.1] : (-1 : ℝ) < t),
                  not_le.mpr ht.1, le_of_lt ht.2]
              · by_cases heq4 : z = 2
                · subst heq4
                  refine (glue hc_r.continuousAt (continuousAt_const (y := (0 : ℝ)))
                    (by norm_num [hermP''])).congr ?_
                  filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
                  rw [Set.mem_Ioi] at ht
                  unfold cutoff''
                  rw [if_neg (not_le.mpr (by linarith : (-2 : ℝ) < t)),
                      if_neg (not_le.mpr (by linarith : (-1 : ℝ) < t)),
                      if_neg (not_le.mpr ht)]
                · have hgt4 : 2 < z := lt_of_le_of_ne (not_lt.mp h4) (Ne.symm heq4)
                  refine (continuousAt_const (y := (0 : ℝ))).congr ?_
                  filter_upwards [Ioi_mem_nhds hgt4] with t ht
                  rw [Set.mem_Ioi] at ht
                  simp [cutoff'', not_le.mpr (by linarith : (-2 : ℝ) < t),
                    not_le.mpr (by linarith : (-1 : ℝ) < t),
                    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr ht]

/-- Elementary bound `s * exp(-s/2) ≤ 2` for `s ≥ 0`. -/
lemma mul_exp_neg_half_le_two (s : ℝ) : s * Real.exp (-(s / 2)) ≤ 2 := by
  have h1 : 1 + s / 2 ≤ Real.exp (s / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (s / 2)
  have h2 : s ≤ 2 * Real.exp (s / 2) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2

/-- Approximate identity for the heat kernel at `(x, t)` as `ε → 0⁺`. -/
lemma heatK_approx_identity {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ y s : ℝ, s ∈ Set.Icc 0 T → |u y s| ≤ M)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) (𝓝[>] 0) (𝓝 (u x t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hMpos : 0 ≤ M := le_trans (abs_nonneg _) (hM x t ⟨le_of_lt ht.1, ht.2⟩)
  have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ => u p.1 p.2)
      (Set.univ ×ˢ Set.Icc 0 T) (x, t) := hu_cont (x, t) ⟨trivial, le_of_lt ht.1, ht.2⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨r, hr_pos, hr_prop⟩ := hcont_at (η / 2) (half_pos hη)
  set ε₀ := min (min (t / 2) (r / 2)) (r ^ 2 * η / (64 * (M + 1)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (half_pos ht.1) (half_pos hr_pos)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε ⟨hε_pos, hε_lt⟩
  have hε_t : ε < t / 2 := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_r : ε < r / 2 := lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_tail : ε < r ^ 2 * η / (64 * (M + 1)) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hts_mem : t - ε ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
  have hK_shift : ∫ y : ℝ, heatK ε (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun z => heatK ε z) volume x, integral_heatK hε_pos]
  have hint_K : Integrable (fun y : ℝ => heatK ε (x - y)) :=
    (integrable_heatK hε_pos).comp_sub_left x
  have hu_c : Continuous (fun y : ℝ => u y (t - ε)) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hts_mem⟩)
  have hint_Ku : Integrable (fun y : ℝ => heatK ε (x - y) * u y (t - ε)) :=
    (hint_K.mul_const M).mono' (((heatK_continuous ε).comp (continuous_const.sub continuous_id)).mul
      hu_c).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hε_pos _)]
        exact mul_le_mul_of_nonneg_left (hM y (t - ε) hts_mem) (heatK_nonneg hε_pos _))
  have hdiff_eq : (∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) - u x t =
      ∫ y : ℝ, heatK ε (x - y) * (u y (t - ε) - u x t) := by
    have hconst : ∫ y : ℝ, heatK ε (x - y) * u x t = u x t := by
      rw [integral_mul_const, hK_shift, one_mul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint_Ku (hint_K.mul_const (u x t))]
    congr 1; ext y; ring
  rw [Real.dist_eq, hdiff_eq]
  -- Pointwise bound by (η/2) * K_ε(x-y) + (32 * M * ε / r²) * K_{2ε}(x-y)
  have hpw : ∀ y : ℝ,
      |heatK ε (x - y) * (u y (t - ε) - u x t)| ≤
        (η / 2) * heatK ε (x - y) + (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y) := by
    intro y
    rw [abs_mul, abs_of_pos (heatK_pos hε_pos _)]
    by_cases hy : |y - x| < r
    · have hdist_p : dist (y, t - ε) (x, t) < r := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt hy ?_
        have : t - ε - t = -ε := by ring
        rw [this, abs_neg, abs_of_pos hε_pos]; linarith
      have hu_diff : |u y (t - ε) - u x t| < η / 2 := by
        simpa [Real.dist_eq] using hr_prop ⟨trivial, hts_mem⟩ hdist_p
      have h1 : heatK ε (x - y) * |u y (t - ε) - u x t| ≤ (η / 2) * heatK ε (x - y) := by
        nlinarith [heatK_nonneg hε_pos (x - y)]
      have h2 : 0 ≤ (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y) :=
        mul_nonneg (by positivity) (heatK_nonneg (by positivity) _)
      linarith
    · push Not at hy
      have hu_diff : |u y (t - ε) - u x t| ≤ 2 * M := by
        calc |u y (t - ε) - u x t| ≤ |u y (t - ε)| + |u x t| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM y (t - ε) hts_mem) (hM x t ⟨le_of_lt ht.1, ht.2⟩)
          _ = 2 * M := by ring
      have hz2 : r ^ 2 ≤ (x - y) ^ 2 := by
        rw [← sq_abs (x - y), abs_sub_comm]
        nlinarith
      have hK_bd : heatK ε (x - y) ≤ (16 * ε / r ^ 2) * heatK (2 * ε) (x - y) := by
        set z := x - y
        have h1 : heatK ε z ≤ (z ^ 2 / r ^ 2) * heatK ε z := by
          have : 1 ≤ z ^ 2 / r ^ 2 := (one_le_div (sq_pos_of_pos hr_pos)).mpr hz2
          nlinarith [heatK_nonneg hε_pos z]
        have h2 : z ^ 2 * heatK ε z ≤ 16 * ε * heatK (2 * ε) z := by
          unfold heatK
          have hsplit : Real.exp (-z ^ 2 / (4 * ε)) =
              Real.exp (-(z ^ 2 / (4 * ε) / 2)) * Real.exp (-z ^ 2 / (4 * (2 * ε))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          have hme := mul_exp_neg_half_le_two (z ^ 2 / (4 * ε))
          have hsq2 : Real.sqrt (4 * Real.pi * (2 * ε)) =
              Real.sqrt 2 * Real.sqrt (4 * Real.pi * ε) := by
            rw [show 4 * Real.pi * (2 * ε) = 2 * (4 * Real.pi * ε) by ring,
                Real.sqrt_mul (by norm_num)]
          rw [hsq2, mul_inv]
          have hze : z ^ 2 * Real.exp (-(z ^ 2 / (4 * ε) / 2)) ≤ 8 * ε := by
            have := mul_le_mul_of_nonneg_left hme (show 0 ≤ 4 * ε by positivity)
            have heq : 4 * ε * (z ^ 2 / (4 * ε) * Real.exp (-(z ^ 2 / (4 * ε) / 2))) =
                z ^ 2 * Real.exp (-(z ^ 2 / (4 * ε) / 2)) := by
              field_simp [ne_of_gt hε_pos]
            linarith
          have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hinv2 : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
            rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hs2
          have hpos : 0 ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * ε))) := by
            positivity
          calc z ^ 2 * ((Real.sqrt (4 * Real.pi * ε))⁻¹ *
                (Real.exp (-(z ^ 2 / (4 * ε) / 2)) * Real.exp (-z ^ 2 / (4 * (2 * ε)))))
              = (z ^ 2 * Real.exp (-(z ^ 2 / (4 * ε) / 2))) *
                ((Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * ε)))) := by ring
            _ ≤ (8 * ε) * ((Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * ε)))) :=
                mul_le_mul_of_nonneg_right hze hpos
            _ ≤ (16 * ε * (Real.sqrt 2)⁻¹) *
                ((Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-z ^ 2 / (4 * (2 * ε)))) := by
                refine mul_le_mul_of_nonneg_right ?_ hpos
                nlinarith
            _ = 16 * ε * ((Real.sqrt 2)⁻¹ * (Real.sqrt (4 * Real.pi * ε))⁻¹ *
                Real.exp (-z ^ 2 / (4 * (2 * ε)))) := by ring
        have h3 : (z ^ 2 / r ^ 2) * heatK ε z ≤ (16 * ε / r ^ 2) * heatK (2 * ε) z := by
          have : (z ^ 2 / r ^ 2) * heatK ε z = (z ^ 2 * heatK ε z) / r ^ 2 := by ring
          rw [this, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right h2 (sq_nonneg r)
        exact le_trans h1 h3
      have h1 : 0 ≤ (η / 2) * heatK ε (x - y) :=
        mul_nonneg (le_of_lt (half_pos hη)) (heatK_nonneg hε_pos _)
      have h2 : heatK ε (x - y) * |u y (t - ε) - u x t| ≤
          (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y) := by
        calc heatK ε (x - y) * |u y (t - ε) - u x t|
            ≤ heatK ε (x - y) * (2 * M) :=
              mul_le_mul_of_nonneg_left hu_diff (heatK_nonneg hε_pos _)
          _ ≤ (16 * ε / r ^ 2) * heatK (2 * ε) (x - y) * (2 * M) :=
              mul_le_mul_of_nonneg_right hK_bd (by positivity)
          _ = (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y) := by ring
      linarith
  have hint_rhs : Integrable (fun y : ℝ =>
      (η / 2) * heatK ε (x - y) + (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y)) :=
    (hint_K.const_mul _).add (((integrable_heatK (by positivity)).comp_sub_left x).const_mul _)
  have hint_diff : Integrable (fun y : ℝ => heatK ε (x - y) * (u y (t - ε) - u x t)) :=
    (hint_Ku.sub (hint_K.mul_const (u x t))).congr (Eventually.of_forall fun y => by dsimp; ring)
  have hK2_shift : ∫ y : ℝ, heatK (2 * ε) (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun z => heatK (2 * ε) z) volume x,
        integral_heatK (by positivity)]
  calc |∫ y : ℝ, heatK ε (x - y) * (u y (t - ε) - u x t)|
      ≤ ∫ y : ℝ, |heatK ε (x - y) * (u y (t - ε) - u x t)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, ((η / 2) * heatK ε (x - y) + (32 * M * ε / r ^ 2) * heatK (2 * ε) (x - y)) :=
        integral_mono hint_diff.abs hint_rhs hpw
    _ = (η / 2) * (∫ y : ℝ, heatK ε (x - y)) +
        (32 * M * ε / r ^ 2) * (∫ y : ℝ, heatK (2 * ε) (x - y)) := by
        rw [integral_add (hint_K.const_mul _)
              (((integrable_heatK (by positivity)).comp_sub_left x).const_mul _),
            integral_const_mul, integral_const_mul]
    _ = η / 2 + 32 * M * ε / r ^ 2 := by rw [hK_shift, hK2_shift, mul_one, mul_one]
    _ < η := by
        have hlt2 : 32 * M * ε / r ^ 2 < η / 2 := by
          rw [div_lt_iff₀ (sq_pos_of_pos hr_pos)]
          have hm : 64 * (M + 1) * ε < r ^ 2 * η := by
            have := (lt_div_iff₀ (by positivity : 0 < 64 * (M + 1))).mp hε_tail
            linarith
          nlinarith
        linarith

/-- Continuity of `δ ↦ ∫ y, K(t - δ, x - y) u(y, δ)` as `δ → 0⁺`. -/
lemma heatK_initial_limit {T M : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ y s : ℝ, s ∈ Set.Icc 0 T → |u y s| ≤ M)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu0 : ∀ y : ℝ, u y 0 = u₀ y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    Tendsto (fun δ : ℝ => ∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, heatK t (x - y) * u₀ y)) := by
  have hMpos : 0 ≤ M := le_trans (abs_nonneg _) (hM x t ⟨le_of_lt ht.1, ht.2⟩)
  -- Uniform integrable Gaussian bound on δ ∈ (0, t/2): K(t-δ, z) ≤ √2 * K(t, z)
  let bound : ℝ → ℝ := fun y => Real.sqrt 2 * M * heatK t (x - y)
  have hbound_int : Integrable bound := ((integrable_heatK ht.1).comp_sub_left x).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Ioo_mem_nhdsGT (half_pos ht.1)] with δ ⟨hδ0, hδt⟩
    have hδ_mem : δ ∈ Set.Icc 0 T := ⟨le_of_lt hδ0, le_trans (le_of_lt (by linarith)) ht.2⟩
    have huc : Continuous (fun y : ℝ => u y δ) :=
      hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hδ_mem⟩)
    exact (((heatK_continuous (t - δ)).comp (continuous_const.sub continuous_id)).mul
      huc).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (half_pos ht.1)] with δ ⟨hδ0, hδt⟩
    refine Eventually.of_forall fun y => ?_
    have hδ_mem : δ ∈ Set.Icc 0 T := ⟨le_of_lt hδ0, le_trans (le_of_lt (by linarith)) ht.2⟩
    have htd : 0 < t - δ := by linarith
    have htd_ge : t / 2 ≤ t - δ := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos htd _)]
    have htpos : 0 < t := ht.1
    have hK_le : heatK (t - δ) (x - y) ≤ Real.sqrt 2 * heatK t (x - y) := by
      unfold heatK
      have hexp : Real.exp (-(x - y) ^ 2 / (4 * (t - δ))) ≤ Real.exp (-(x - y) ^ 2 / (4 * t)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsq : (Real.sqrt (4 * Real.pi * (t - δ)))⁻¹ ≤
          Real.sqrt 2 * (Real.sqrt (4 * Real.pi * t))⁻¹ := by
        have h1 : 4 * Real.pi * t ≤ 2 * (4 * Real.pi * (t - δ)) := by nlinarith [Real.pi_pos]
        have h2 : Real.sqrt (4 * Real.pi * t) ≤
            Real.sqrt 2 * Real.sqrt (4 * Real.pi * (t - δ)) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt h1
        have hp1 : 0 < Real.sqrt (4 * Real.pi * (t - δ)) := Real.sqrt_pos.mpr (by positivity)
        have hp2 : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
        linarith
      have hmul := mul_le_mul hsq hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      linarith
    calc heatK (t - δ) (x - y) * |u y δ|
        ≤ (Real.sqrt 2 * heatK t (x - y)) * M :=
          mul_le_mul hK_le (hM y δ hδ_mem) (abs_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg 2) (heatK_nonneg htpos _))
      _ = bound y := by dsimp [bound]; ring
  · refine Eventually.of_forall fun y => ?_
    rw [← hu0 y]
    have hK_tend : Tendsto (fun δ : ℝ => heatK (t - δ) (x - y)) (𝓝[>] 0) (𝓝 (heatK t (x - y))) := by
      have hc : ContinuousAt (fun s : ℝ => heatK s (x - y)) t :=
        (hasDerivAt_heatK_tau ht.1 (x - y)).continuousAt
      have hsub : Tendsto (fun δ : ℝ => t - δ) (𝓝[>] 0) (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub (continuousAt_id.mono_left nhdsWithin_le_nhds)
      rw [sub_zero] at hsub
      exact hc.tendsto.comp hsub
    have hu_tend : Tendsto (fun δ : ℝ => u y δ) (𝓝[>] 0) (𝓝 (u y 0)) := by
      have hc := hu_cont (y, 0) ⟨trivial, le_rfl, le_trans (le_of_lt ht.1) ht.2⟩
      have hmap : Tendsto (fun δ : ℝ => (y, δ)) (𝓝[>] 0) (𝓝[Set.univ ×ˢ Set.Icc 0 T] (y, 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuousAt_const.prodMk continuousAt_id).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT ht.1] with δ ⟨hδ0, hδt⟩
        exact ⟨trivial, le_of_lt hδ0, le_trans (le_of_lt hδt) ht.2⟩
      exact hc.tendsto.comp hmap
    exact hK_tend.mul hu_tend

lemma intervalIntegrable_integral_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun s => ∫ y in a..b, H y s) volume c d := by
  have hint_prod : IntegrableOn (Function.uncurry H) (Set.Ioc a b ×ˢ Set.Ioc c d) :=
    (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hint_s : Integrable (fun s => ∫ y in Set.Ioc a b, H y s) (volume.restrict (Set.Ioc c d)) :=
    hint_prod.integral_prod_right
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  exact hint_s.congr (Eventually.of_forall fun s => (intervalIntegral.integral_of_le hab).symm)

lemma intervalIntegral_cutoff_eq_integral {R : ℝ} (hR : 0 < R) (h : ℝ → ℝ) :
    ∫ y in (-2 * R)..(2 * R), cutoff (y / R) * h y = ∫ y : ℝ, cutoff (y / R) * h y := by
  rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_indicator measurableSet_Ioc]
  congr 1; ext y
  by_cases hy : y ∈ Set.Ioc (-2 * R) (2 * R)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hle | hgt
    · have : y / R ≤ -2 := (div_le_iff₀ hR).mpr (by linarith)
      simp [cutoff, this]
    · have : 2 < y / R := (lt_div_iff₀ hR).mpr (by linarith)
      simp [cutoff, not_le.mpr (by linarith : (-2 : ℝ) < y / R),
        not_le.mpr (by linarith : (-1 : ℝ) < y / R),
        not_le.mpr (by linarith : (1 : ℝ) < y / R), not_le.mpr this]

lemma tendsto_integral_cutoff_mul {h : ℝ → ℝ} (hh : Integrable h) :
    Tendsto (fun R : ℝ => ∫ y : ℝ, cutoff (y / R) * h y) atTop (𝓝 (∫ y : ℝ, h y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖h y‖) ?_ ?_ hh.norm ?_
  · exact Eventually.of_forall fun R =>
      ((cutoff_continuous.comp (continuous_id.div_const R)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable)
  · exact Eventually.of_forall fun R => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_bounds _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_bounds _).2
  · refine Eventually.of_forall fun y => ?_
    have hev : ∀ᶠ R : ℝ in atTop, cutoff (y / R) * h y = h y := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 (|y| + 1))] with R hR
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
      have hyR : |y| < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
      have h1 : -1 < y / R := by
        rw [lt_div_iff₀ hRpos]; linarith [(abs_lt.mp hyR).1]
      have h2 : y / R ≤ 1 := by
        rw [div_le_iff₀ hRpos]; linarith [(abs_lt.mp hyR).2]
      have hc : cutoff (y / R) = 1 := by
        simp [cutoff, not_le.mpr (by linarith : (-2 : ℝ) < y / R),
          not_le.mpr h1, h2]
      rw [hc, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun R hR => hR.symm)


lemma heatK_continuousOn_box {x t a b c d : ℝ} (hdt : d < t) :
    ContinuousOn (fun p : ℝ × ℝ => heatK (t - p.2) (x - p.1))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hts_pos : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, 0 < t - p.2 :=
    fun p hp => by linarith [hp.2.2]
  unfold heatK
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ ?_ (fun p hp =>
      ne_of_gt (Real.sqrt_pos.mpr (by have := hts_pos p hp; positivity)))
    exact Real.continuous_sqrt.comp_continuousOn
      (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
  · refine Real.continuous_exp.comp_continuousOn ?_
    exact ContinuousOn.div
      (((continuous_const.sub continuous_fst).pow 2).neg).continuousOn
      (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
      (fun p hp => by have := hts_pos p hp; positivity)

lemma heatKyy_continuousOn_box {x t a b c d : ℝ} (hdt : d < t) :
    ContinuousOn (fun p : ℝ × ℝ => heatKyy (t - p.2) (x - p.1))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hts_pos : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, 0 < t - p.2 :=
    fun p hp => by linarith [hp.2.2]
  unfold heatKyy
  refine ContinuousOn.mul (ContinuousOn.sub ?_ ?_) (heatK_continuousOn_box hdt)
  · exact ContinuousOn.div
      ((continuous_const.sub continuous_fst).pow 2).continuousOn
      (continuous_const.mul ((continuous_const.sub continuous_snd).pow 2)).continuousOn
      (fun p hp => by have := hts_pos p hp; positivity)
  · exact ContinuousOn.div continuousOn_const
      (continuous_const.mul (continuous_const.sub continuous_snd)).continuousOn
      (fun p hp => by have := hts_pos p hp; positivity)

lemma duhamel_Kf_box_int {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t δ ε R : ℝ} (ht : t ∈ Set.Ioc 0 T) (hδ : 0 < δ) (hε : 0 < ε)
    (hδe : δ < t - ε) (hRpos : 0 < R) :
    IntervalIntegrable (fun s => ∫ y in (-2 * R)..(2 * R),
      heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) volume δ (t - ε) := by
  refine intervalIntegrable_integral_of_continuousOn (by linarith) (le_of_lt hδe) ?_
  have hsub1 : Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε) ⊆
      Set.univ ×ˢ Set.Icc 0 T := fun p hp =>
    ⟨trivial, le_trans (le_of_lt hδ) hp.2.1, le_trans hp.2.2 (by linarith [ht.2])⟩
  have hcut_c : ContinuousOn (fun p : ℝ × ℝ => cutoff (p.1 / R))
      (Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε)) :=
    (cutoff_continuous.comp (continuous_fst.div_const R)).continuousOn
  exact ((heatK_continuousOn_box (by linarith)).mul hcut_c).mul
    (fFun_continuous.comp_continuousOn (hu_cont.mono hsub1))

lemma duhamel_Kf_int_y {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t s : ℝ} (ht : t ∈ Set.Ioc 0 T) (hs : s ∈ Set.Ioo 0 t) :
    Integrable (fun y : ℝ => heatK (t - s) (x - y) * fFun (u y s)) := by
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hs_mem : s ∈ Set.Icc 0 T := ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
  have huc : Continuous (fun y : ℝ => u y s) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs_mem⟩)
  refine (((integrable_heatK hts).comp_sub_left x).mul_const (2 : ℝ)).mono'
    ((((heatK_continuous (t - s)).comp (continuous_const.sub continuous_id)).mul
      (fFun_continuous.comp huc)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hts _),
      abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds (u y s)).1)]
  exact mul_le_mul_of_nonneg_left (fFun_bounds (u y s)).2 (heatK_nonneg hts _)

lemma duhamel_G_abs_le {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t s : ℝ} (ht : t ∈ Set.Ioc 0 T) (hs : s ∈ Set.Ioo 0 t) :
    |∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)| ≤ 2 := by
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hK_shift : ∫ y : ℝ, heatK (t - s) (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun z => heatK (t - s) z) volume x, integral_heatK hts]
  calc |∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)|
      ≤ ∫ y : ℝ, |heatK (t - s) (x - y) * fFun (u y s)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, heatK (t - s) (x - y) * 2 := by
        refine integral_mono (duhamel_Kf_int_y hu_cont x ht hs).abs
          (((integrable_heatK hts).comp_sub_left x).mul_const 2) fun y => ?_
        rw [abs_mul, abs_of_pos (heatK_pos hts _),
            abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds (u y s)).1)]
        exact mul_le_mul_of_nonneg_left (fFun_bounds (u y s)).2 (heatK_nonneg hts _)
    _ = 2 := by rw [integral_mul_const, hK_shift, one_mul]

/-- Double integration by parts in space for fixed `s ∈ (0, t)` on `[-2R, 2R]`. -/
lemma duhamel_IBP {T : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hux : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → HasDerivAt (fun z => u z s) (ux y s) y)
    (huxx : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → HasDerivAt (fun z => ux z s) (uxx y s) y)
    (hpde : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → ut y s - uxx y s = fFun (u y s))
    (x : ℝ) {t s R : ℝ} (ht : t ∈ Set.Ioc 0 T) (hs : s ∈ Set.Ioo 0 t) (hRpos : 0 < R) :
    (∫ y in (-2 * R)..(2 * R),
      (-heatKyy (t - s) (x - y) * cutoff (y / R) * u y s +
        heatK (t - s) (x - y) * cutoff (y / R) * ut y s)) -
    (∫ y in (-2 * R)..(2 * R),
      heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) =
    ∫ y in (-2 * R)..(2 * R),
      (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s := by
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hs_Ioc : s ∈ Set.Ioc 0 T := ⟨hs.1, le_trans (le_of_lt hs.2) ht.2⟩
  have hs_Icc : s ∈ Set.Icc 0 T := ⟨le_of_lt hs_Ioc.1, hs_Ioc.2⟩
  let g : ℝ → ℝ := fun y => heatK (t - s) (x - y) * cutoff (y / R)
  let g' : ℝ → ℝ := fun y =>
    -heatKy (t - s) (x - y) * cutoff (y / R) +
    heatK (t - s) (x - y) * (cutoff' (y / R) / R)
  let g'' : ℝ → ℝ := fun y =>
    heatKyy (t - s) (x - y) * cutoff (y / R) +
    (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
      heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2))
  have hg_deriv : ∀ y, HasDerivAt g (g' y) y := by
    intro y
    have h1 : HasDerivAt (fun z => heatK (t - s) (x - z)) (-heatKy (t - s) (x - y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => x - z) (-1) y := by
        have := (hasDerivAt_const y x).sub (hasDerivAt_id y); rwa [zero_sub] at this
      have hc := (hasDerivAt_heatK_y hts (x - y)).comp y hlin
      rwa [mul_neg_one] at hc
    have h2 : HasDerivAt (fun z => cutoff (z / R)) (cutoff' (y / R) / R) y := by
      have hc := (hasDerivAt_cutoff (y / R)).comp y ((hasDerivAt_id y).div_const R)
      have hdeq : cutoff' (y / R) * (1 / R) = cutoff' (y / R) / R := by ring
      rwa [hdeq] at hc
    exact h1.mul h2
  have hg'_deriv : ∀ y, HasDerivAt g' (g'' y) y := by
    intro y
    have h1 : HasDerivAt (fun z => heatK (t - s) (x - z)) (-heatKy (t - s) (x - y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => x - z) (-1) y := by
        have := (hasDerivAt_const y x).sub (hasDerivAt_id y); rwa [zero_sub] at this
      have hc := (hasDerivAt_heatK_y hts (x - y)).comp y hlin
      rwa [mul_neg_one] at hc
    have h2 : HasDerivAt (fun z => -heatKy (t - s) (x - z)) (heatKyy (t - s) (x - y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => x - z) (-1) y := by
        have := (hasDerivAt_const y x).sub (hasDerivAt_id y); rwa [zero_sub] at this
      have hc := ((hasDerivAt_heatKy_y hts (x - y)).comp y hlin).neg
      have hdeq : -(heatKyy (t - s) (x - y) * -1) = heatKyy (t - s) (x - y) := by ring
      rwa [hdeq] at hc
    have h3 : HasDerivAt (fun z => cutoff (z / R)) (cutoff' (y / R) / R) y := by
      have hc := (hasDerivAt_cutoff (y / R)).comp y ((hasDerivAt_id y).div_const R)
      have hdeq : cutoff' (y / R) * (1 / R) = cutoff' (y / R) / R := by ring
      rwa [hdeq] at hc
    have h4 : HasDerivAt (fun z => cutoff' (z / R) / R) (cutoff'' (y / R) / R ^ 2) y := by
      have hc := ((hasDerivAt_cutoff' (y / R)).comp y ((hasDerivAt_id y).div_const R)).div_const R
      have hdeq : cutoff'' (y / R) * (1 / R) / R = cutoff'' (y / R) / R ^ 2 := by
        field_simp [ne_of_gt hRpos]
      rwa [hdeq] at hc
    have hsum := (h2.mul h3).add (h1.mul h4)
    have hdeq : heatKyy (t - s) (x - y) * cutoff (y / R) +
        -heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        (-heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
          heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) = g'' y := by
      dsimp [g'']; ring
    rw [hdeq] at hsum; exact hsum
  have hg_end1 : g (2 * R) = 0 := by
    have hdiv : (2 * R) / R = 2 := by field_simp [ne_of_gt hRpos]
    dsimp [g]; rw [hdiv]; norm_num [cutoff, hermP]
  have hg_end2 : g (-2 * R) = 0 := by
    have hdiv : (-2 * R) / R = -2 := by field_simp [ne_of_gt hRpos]
    dsimp [g]; rw [hdiv]; norm_num [cutoff]
  have hg'_end1 : g' (2 * R) = 0 := by
    have hdiv : (2 * R) / R = 2 := by field_simp [ne_of_gt hRpos]
    dsimp [g']; rw [hdiv]; norm_num [cutoff, cutoff', hermP, hermP']
  have hg'_end2 : g' (-2 * R) = 0 := by
    have hdiv : (-2 * R) / R = -2 := by field_simp [ne_of_gt hRpos]
    dsimp [g']; rw [hdiv]; norm_num [cutoff, cutoff']
  have huc : Continuous (fun y => u y s) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs_Icc⟩)
  have huxc : Continuous (fun y => ux y s) :=
    hux_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs_Ioc⟩)
  have huxxc : Continuous (fun y => uxx y s) :=
    huxx_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs_Ioc⟩)
  have hutc : Continuous (fun y => ut y s) :=
    hut_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs_Ioc⟩)
  have hg'_c : Continuous g' := by
    dsimp [g']
    exact ((((heatKy_continuous (t - s)).comp (continuous_const.sub continuous_id)).neg).mul
      (cutoff_continuous.comp (continuous_id.div_const R))).add
      (((heatK_continuous (t - s)).comp (continuous_const.sub continuous_id)).mul
        ((cutoff'_continuous.comp (continuous_id.div_const R)).div_const R))
  have hg''_c : Continuous g'' := by
    dsimp [g'']
    exact (((heatKyy_continuous (t - s)).comp (continuous_const.sub continuous_id)).mul
      (cutoff_continuous.comp (continuous_id.div_const R))).add
      ((((continuous_const.mul ((heatKy_continuous (t - s)).comp
          (continuous_const.sub continuous_id))).mul
        ((cutoff'_continuous.comp (continuous_id.div_const R)).div_const R))).add
        (((heatK_continuous (t - s)).comp (continuous_const.sub continuous_id)).mul
          ((cutoff''_continuous.comp (continuous_id.div_const R)).div_const (R ^ 2))))
  have hibp1 : ∫ y in (-2 * R)..(2 * R), g y * uxx y s =
      -(∫ y in (-2 * R)..(2 * R), g' y * ux y s) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ => hg_deriv y) (fun y _ => huxx y s hs_Ioc)
      (hg'_c.intervalIntegrable (-2 * R) (2 * R)) (huxxc.intervalIntegrable (-2 * R) (2 * R))
    rw [hg_end1, hg_end2] at h; linarith
  have hibp2 : ∫ y in (-2 * R)..(2 * R), g' y * ux y s =
      -(∫ y in (-2 * R)..(2 * R), g'' y * u y s) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ => hg'_deriv y) (fun y _ => hux y s hs_Ioc)
      (hg''_c.intervalIntegrable (-2 * R) (2 * R)) (huxc.intervalIntegrable (-2 * R) (2 * R))
    rw [hg'_end1, hg'_end2] at h; linarith
  have hibp : ∫ y in (-2 * R)..(2 * R), g y * uxx y s =
      ∫ y in (-2 * R)..(2 * R), g'' y * u y s := by linarith
  have hFs_int : IntervalIntegrable (fun y =>
      -heatKyy (t - s) (x - y) * cutoff (y / R) * u y s +
      heatK (t - s) (x - y) * cutoff (y / R) * ut y s) volume (-2 * R) (2 * R) :=
    (((((heatKyy_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).neg.mul
      (cutoff_continuous.comp (continuous_id.div_const R))).mul huc).add
      ((((heatK_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
        (cutoff_continuous.comp (continuous_id.div_const R))).mul hutc)).intervalIntegrable
      (-2 * R) (2 * R)
  have hgf_int : IntervalIntegrable (fun y => g y * fFun (u y s)) volume (-2 * R) (2 * R) :=
    ((((heatK_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
      (cutoff_continuous.comp (continuous_id.div_const R))).mul
      (fFun_continuous.comp huc)).intervalIntegrable (-2 * R) (2 * R)
  have hgu_int : IntervalIntegrable (fun y => g y * uxx y s) volume (-2 * R) (2 * R) :=
    ((((heatK_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
      (cutoff_continuous.comp (continuous_id.div_const R))).mul huxxc).intervalIntegrable
      (-2 * R) (2 * R)
  have hKy_int : IntervalIntegrable (fun y =>
      heatKyy (t - s) (x - y) * cutoff (y / R) * u y s) volume (-2 * R) (2 * R) :=
    ((((heatKyy_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
      (cutoff_continuous.comp (continuous_id.div_const R))).mul huc).intervalIntegrable
      (-2 * R) (2 * R)
  have herr_int : IntervalIntegrable (fun y =>
      (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s) volume (-2 * R) (2 * R) :=
    ((((continuous_const (y := (-2 : ℝ))).mul ((heatKy_continuous (t - s)).comp
        ((continuous_const (y := x)).sub continuous_id))).mul
      ((cutoff'_continuous.comp (continuous_id.div_const R)).div_const R)).add
      (((heatK_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
        ((cutoff''_continuous.comp (continuous_id.div_const R)).div_const (R ^ 2)))).mul huc
      |>.intervalIntegrable (-2 * R) (2 * R)
  have hdiff_y : (fun y =>
      (-heatKyy (t - s) (x - y) * cutoff (y / R) * u y s +
        heatK (t - s) (x - y) * cutoff (y / R) * ut y s) - g y * fFun (u y s)) =
      fun y => g y * uxx y s - heatKyy (t - s) (x - y) * cutoff (y / R) * u y s := by
    ext y; dsimp [g]; rw [← hpde y s hs_Ioc]; ring
  have hg''_split : (fun y => g'' y * u y s) = fun y =>
      heatKyy (t - s) (x - y) * cutoff (y / R) * u y s +
      (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s := by
    ext y; dsimp [g'']; ring
  rw [show (fun y => heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) =
      fun y => g y * fFun (u y s) from rfl,
      ← intervalIntegral.integral_sub hFs_int hgf_int, hdiff_y,
      intervalIntegral.integral_sub hgu_int hKy_int, hibp, hg''_split,
      intervalIntegral.integral_add hKy_int herr_int]
  ring

/-- Spatial cutoff error bound for a fixed `s ∈ (0, t - ε]`. -/
lemma duhamel_errY_bound {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ y s : ℝ, s ∈ Set.Icc 0 T → |u y s| ≤ M)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t s ε R : ℝ} (ht : t ∈ Set.Ioc 0 T) (hε : 0 < ε) (hRpos : 0 < R)
    (hs0 : 0 ≤ s) (hse : s ≤ t - ε) :
    ‖∫ y in (-2 * R)..(2 * R),
      (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s‖ ≤
      M * (8 / (R * Real.sqrt ε) + 15 / R ^ 2) := by
  have hMpos : 0 ≤ M := le_trans (abs_nonneg _) (hM x t ⟨le_of_lt ht.1, ht.2⟩)
  have hts : 0 < t - s := by linarith
  have hts_ge : ε ≤ t - s := by linarith
  have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs0, by linarith [ht.2]⟩
  have huc : Continuous (fun y => u y s) :=
    hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := s)))
      (fun y => ⟨trivial, hs_Icc⟩)
  let errY : ℝ → ℝ := fun y =>
    (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
      heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s
  let dom : ℝ → ℝ := fun y =>
    M * ((4 / R) * |heatKy (t - s) (x - y)| + (15 / R ^ 2) * heatK (t - s) (x - y))
  have hdom_int : Integrable dom :=
    ((((integrable_abs_heatKy hts).comp_sub_left x).const_mul (4 / R)).add
      (((integrable_heatK hts).comp_sub_left x).const_mul (15 / R ^ 2))).const_mul M
  have herr_pw : ∀ y : ℝ, |errY y| ≤ dom y := by
    intro y; dsimp [errY, dom]; rw [abs_mul]
    have h1 : |-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
        heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)| ≤
        (4 / R) * |heatKy (t - s) (x - y)| + (15 / R ^ 2) * heatK (t - s) (x - y) := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_div, abs_of_pos hRpos]
        have hdiv : |cutoff' (y / R)| / R ≤ 2 / R :=
          div_le_div_of_nonneg_right (abs_cutoff'_le (y / R)) (le_of_lt hRpos)
        calc 2 * |heatKy (t - s) (x - y)| * (|cutoff' (y / R)| / R)
            ≤ 2 * |heatKy (t - s) (x - y)| * (2 / R) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (4 / R) * |heatKy (t - s) (x - y)| := by ring
      · rw [abs_mul, abs_of_pos (heatK_pos hts _), abs_div, abs_of_pos (sq_pos_of_pos hRpos)]
        have hdiv : |cutoff'' (y / R)| / R ^ 2 ≤ 15 / R ^ 2 :=
          div_le_div_of_nonneg_right (abs_cutoff''_le (y / R)) (sq_nonneg R)
        calc heatK (t - s) (x - y) * (|cutoff'' (y / R)| / R ^ 2)
            ≤ heatK (t - s) (x - y) * (15 / R ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv (heatK_nonneg hts _)
          _ = (15 / R ^ 2) * heatK (t - s) (x - y) := by ring
    calc |-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
          heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)| * |u y s|
        ≤ ((4 / R) * |heatKy (t - s) (x - y)| +
          (15 / R ^ 2) * heatK (t - s) (x - y)) * M :=
          mul_le_mul h1 (hM y s hs_Icc) (abs_nonneg _)
            (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
              (mul_nonneg (by positivity) (heatK_nonneg hts _)))
      _ = M * ((4 / R) * |heatKy (t - s) (x - y)| +
          (15 / R ^ 2) * heatK (t - s) (x - y)) := by ring
  have herr_int_Ioc : IntegrableOn (fun y => |errY y|) (Set.Ioc (-2 * R) (2 * R)) :=
    ((((continuous_const (y := (-2 : ℝ))).mul ((heatKy_continuous (t - s)).comp
        ((continuous_const (y := x)).sub continuous_id))).mul
      ((cutoff'_continuous.comp (continuous_id.div_const R)).div_const R)).add
      (((heatK_continuous (t - s)).comp ((continuous_const (y := x)).sub continuous_id)).mul
        ((cutoff''_continuous.comp (continuous_id.div_const R)).div_const (R ^ 2)))).mul huc
      |>.abs.integrableOn_Ioc
  change ‖∫ y in (-2 * R)..(2 * R), errY y‖ ≤ _
  rw [Real.norm_eq_abs, intervalIntegral.integral_of_le (by linarith)]
  calc |∫ y in Set.Ioc (-2 * R) (2 * R), errY y|
      ≤ ∫ y in Set.Ioc (-2 * R) (2 * R), |errY y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Set.Ioc (-2 * R) (2 * R), dom y :=
        setIntegral_mono_on herr_int_Ioc hdom_int.integrableOn measurableSet_Ioc
          (fun y _ => herr_pw y)
    _ ≤ ∫ y : ℝ, dom y :=
        setIntegral_le_integral hdom_int
          (Eventually.of_forall fun y => le_trans (abs_nonneg _) (herr_pw y))
    _ = M * ((4 / R) * (∫ y : ℝ, |heatKy (t - s) (x - y)|) +
        (15 / R ^ 2) * (∫ y : ℝ, heatK (t - s) (x - y))) := by
        dsimp [dom]
        rw [integral_const_mul,
            integral_add (((integrable_abs_heatKy hts).comp_sub_left x).const_mul _)
              (((integrable_heatK hts).comp_sub_left x).const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ M * ((4 / R) * (2 / Real.sqrt (t - s)) + (15 / R ^ 2) * 1) := by
        have hKy_shift : ∫ y : ℝ, |heatKy (t - s) (x - y)| ≤ 2 / Real.sqrt (t - s) := by
          rw [integral_sub_left_eq_self (fun z => |heatKy (t - s) z|) volume x]
          exact integral_abs_heatKy_le hts
        have hK_shift : ∫ y : ℝ, heatK (t - s) (x - y) = 1 := by
          rw [integral_sub_left_eq_self (fun z => heatK (t - s) z) volume x, integral_heatK hts]
        rw [hK_shift]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hMpos
        exact mul_le_mul_of_nonneg_left hKy_shift (by positivity)
    _ ≤ M * (8 / (R * Real.sqrt ε) + 15 / R ^ 2) := by
        have hdiv_le : 2 / Real.sqrt (t - s) ≤ 2 / Real.sqrt ε :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hts_ge)
        have hmul_le : (4 / R) * (2 / Real.sqrt (t - s)) ≤ 8 / (R * Real.sqrt ε) := by
          calc (4 / R) * (2 / Real.sqrt (t - s))
              ≤ (4 / R) * (2 / Real.sqrt ε) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = 8 / (R * Real.sqrt ε) := by ring
        refine mul_le_mul_of_nonneg_left ?_ hMpos
        linarith

lemma continuousOn_slice_snd {H : ℝ → ℝ → ℝ} {a b c d y : ℝ} (hy : y ∈ Set.Icc a b)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun s => H y s) (Set.Icc c d) :=
  hH.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _s hs => ⟨hy, hs⟩)

/-- Cutoff Duhamel error bound on `[-2R, 2R] × [δ, t - ε]`. -/
lemma duhamel_cutoff_bound {T M : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ}
    (hM : ∀ y s : ℝ, s ∈ Set.Icc 0 T → |u y s| ≤ M)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ => ux p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hut : ∀ y s : ℝ, s ∈ Set.Ioc 0 T →
      HasDerivWithinAt (fun τ => u y τ) (ut y s) (Set.Ioc 0 T) s)
    (hux : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → HasDerivAt (fun z => u z s) (ux y s) y)
    (huxx : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → HasDerivAt (fun z => ux z s) (uxx y s) y)
    (hpde : ∀ y s : ℝ, s ∈ Set.Ioc 0 T → ut y s - uxx y s = fFun (u y s))
    (x : ℝ) {t δ ε R : ℝ} (ht : t ∈ Set.Ioc 0 T) (hδ : 0 < δ) (hε : 0 < ε)
    (hδe : δ < t - ε) (hR : 1 ≤ R) :
    |(∫ y in (-2 * R)..(2 * R), heatK ε (x - y) * cutoff (y / R) * u y (t - ε)) -
     (∫ y in (-2 * R)..(2 * R), heatK (t - δ) (x - y) * cutoff (y / R) * u y δ) -
     (∫ s in δ..(t - ε),
       ∫ y in (-2 * R)..(2 * R),
         heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s))| ≤
      (t - ε - δ) * M * (8 / (R * Real.sqrt ε) + 15 / R ^ 2) := by
  have hRpos : 0 < R := by linarith
  let F : ℝ → ℝ → ℝ := fun y s => heatK (t - s) (x - y) * cutoff (y / R) * u y s
  let Fs : ℝ → ℝ → ℝ := fun y s =>
    -heatKyy (t - s) (x - y) * cutoff (y / R) * u y s +
    heatK (t - s) (x - y) * cutoff (y / R) * ut y s
  have hF_deriv : ∀ y ∈ Set.Icc (-2 * R) (2 * R), ∀ s ∈ Set.Icc δ (t - ε),
      HasDerivAt (fun τ => F y τ) (Fs y s) s := by
    intro y _ s hs
    have hts_pos : 0 < t - s := by linarith [hs.2]
    have hs_Ioo : s ∈ Set.Ioo 0 T := ⟨lt_of_lt_of_le hδ hs.1, by linarith [hs.2, ht.2]⟩
    have hK_s : HasDerivAt (fun τ => heatK (t - τ) (x - y)) (-heatKyy (t - s) (x - y)) s := by
      have hlin : HasDerivAt (fun τ : ℝ => t - τ) (-1) s := by
        have := (hasDerivAt_const s t).sub (hasDerivAt_id s); rwa [zero_sub] at this
      have hc := (hasDerivAt_heatK_tau hts_pos (x - y)).comp s hlin
      rwa [mul_neg_one] at hc
    have hu_s : HasDerivAt (fun τ => u y τ) (ut y s) s :=
      (hut y s ⟨hs_Ioo.1, le_of_lt hs_Ioo.2⟩).hasDerivAt (Ioc_mem_nhds hs_Ioo.1 hs_Ioo.2)
    exact (hK_s.mul_const (cutoff (y / R))).mul hu_s
  have hFs_cont : ContinuousOn (fun p : ℝ × ℝ => Fs p.1 p.2)
      (Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε)) := by
    have hsub1 : Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε) ⊆ Set.univ ×ˢ Set.Icc 0 T :=
      fun p hp => ⟨trivial, le_trans (le_of_lt hδ) hp.2.1, le_trans hp.2.2 (by linarith [ht.2])⟩
    have hsub2 : Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε) ⊆ Set.univ ×ˢ Set.Ioc 0 T :=
      fun p hp => ⟨trivial, lt_of_lt_of_le hδ hp.2.1, le_trans hp.2.2 (by linarith [ht.2])⟩
    have hcut_c : ContinuousOn (fun p : ℝ × ℝ => cutoff (p.1 / R))
        (Set.Icc (-2 * R) (2 * R) ×ˢ Set.Icc δ (t - ε)) :=
      (cutoff_continuous.comp (continuous_fst.div_const R)).continuousOn
    exact (((heatKyy_continuousOn_box (by linarith)).neg.mul hcut_c).mul (hu_cont.mono hsub1)).add
      (((heatK_continuousOn_box (by linarith)).mul hcut_c).mul (hut_cont.mono hsub2))
  have hFTC : ∀ y ∈ Set.uIcc (-2 * R) (2 * R),
      F y (t - ε) - F y δ = ∫ s in δ..(t - ε), Fs y s := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
    · intro s hs; rw [Set.uIcc_of_le (le_of_lt hδe)] at hs; exact hF_deriv y hy s hs
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hδe)]
      exact continuousOn_slice_snd hy hFs_cont
  have hswap : (∫ y in (-2 * R)..(2 * R), F y (t - ε)) -
      (∫ y in (-2 * R)..(2 * R), F y δ) =
      ∫ s in δ..(t - ε), ∫ y in (-2 * R)..(2 * R), Fs y s := by
    have hint1 : IntervalIntegrable (fun y => F y (t - ε)) volume (-2 * R) (2 * R) := by
      have huc : Continuous (fun y => u y (t - ε)) :=
        hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := t - ε)))
          (fun y => ⟨trivial, by linarith, by linarith [ht.2]⟩)
      exact ((((heatK_continuous (t - (t - ε))).comp
          ((continuous_const (y := x)).sub continuous_id)).mul
        (cutoff_continuous.comp (continuous_id.div_const R))).mul huc).intervalIntegrable
        (-2 * R) (2 * R)
    have hint2 : IntervalIntegrable (fun y => F y δ) volume (-2 * R) (2 * R) := by
      have huc : Continuous (fun y => u y δ) :=
        hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := δ)))
          (fun y => ⟨trivial, le_of_lt hδ, by linarith [ht.2]⟩)
      exact ((((heatK_continuous (t - δ)).comp
          ((continuous_const (y := x)).sub continuous_id)).mul
        (cutoff_continuous.comp (continuous_id.div_const R))).mul huc).intervalIntegrable
        (-2 * R) (2 * R)
    rw [← intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_congr hFTC]
    have hprod_int : Integrable (Function.uncurry Fs)
        ((volume.restrict (Set.Ioc (-2 * R) (2 * R))).prod
          (volume.restrict (Set.Ioc δ (t - ε)))) := by
      have h1 : IntegrableOn (Function.uncurry Fs)
          (Set.Ioc (-2 * R) (2 * R) ×ˢ Set.Ioc δ (t - ε)) :=
        (hFs_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    simp_rw [intervalIntegral.integral_of_le (by linarith : -2 * R ≤ 2 * R),
             intervalIntegral.integral_of_le (le_of_lt hδe)]
    exact MeasureTheory.integral_integral_swap hprod_int
  have hFs_s_int : IntervalIntegrable (fun s => ∫ y in (-2 * R)..(2 * R), Fs y s)
      volume δ (t - ε) :=
    intervalIntegrable_integral_of_continuousOn (by linarith) (le_of_lt hδe) hFs_cont
  have hKf_s_int := duhamel_Kf_box_int hu_cont x ht hδ hε hδe hRpos
  have hLHS : (∫ y in (-2 * R)..(2 * R), heatK ε (x - y) * cutoff (y / R) * u y (t - ε)) -
      (∫ y in (-2 * R)..(2 * R), heatK (t - δ) (x - y) * cutoff (y / R) * u y δ) -
      (∫ s in δ..(t - ε), ∫ y in (-2 * R)..(2 * R),
        heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) =
      ∫ s in δ..(t - ε), ∫ y in (-2 * R)..(2 * R),
        (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
          heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s := by
    have hF1 : (fun y => F y (t - ε)) =
        fun y => heatK ε (x - y) * cutoff (y / R) * u y (t - ε) := by
      ext y; dsimp [F]; rw [sub_sub_cancel]
    rw [← hF1, hswap, ← intervalIntegral.integral_sub hFs_s_int hKf_s_int]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (le_of_lt hδe)] at hs
    exact duhamel_IBP hu_cont hut_cont hux_cont huxx_cont hux huxx hpde x ht
      ⟨lt_of_lt_of_le hδ hs.1, by linarith [hs.2]⟩ hRpos
  rw [hLHS]
  have herr_bd : ∀ s ∈ Set.uIoc δ (t - ε),
      ‖∫ y in (-2 * R)..(2 * R),
        (-2 * heatKy (t - s) (x - y) * (cutoff' (y / R) / R) +
          heatK (t - s) (x - y) * (cutoff'' (y / R) / R ^ 2)) * u y s‖ ≤
        M * (8 / (R * Real.sqrt ε) + 15 / R ^ 2) := by
    intro s hs
    rw [Set.uIoc_of_le (le_of_lt hδe)] at hs
    exact duhamel_errY_bound hM hu_cont x ht hε hRpos (by linarith [hs.1]) hs.2
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const herr_bd
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδe)] at hnorm
  linarith

/-- Finite-time Duhamel identity on `[δ, t - ε]`. -/
lemma duhamel_step1 {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u)
    (x : ℝ) {t δ ε : ℝ} (ht : t ∈ Set.Ioc 0 T) (hδ : 0 < δ) (hε : 0 < ε) (hδe : δ < t - ε) :
    (∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) -
    (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) =
    ∫ s in δ..(t - ε), ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s) := by
  obtain ⟨⟨M, hM⟩, hu_cont, _, ut, ux, uxx, hut_cont, hux_cont, huxx_cont,
          hut, hux, huxx, hpde⟩ := hsol
  let G : ℝ → ℝ := fun s => ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)
  have hint_u1 : Integrable (fun y : ℝ => heatK ε (x - y) * u y (t - ε)) := by
    have hts_mem : t - ε ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have huc : Continuous (fun y : ℝ => u y (t - ε)) :=
      hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hts_mem⟩)
    refine (((integrable_heatK hε).comp_sub_left x).mul_const M).mono'
      ((((heatK_continuous ε).comp (continuous_const.sub continuous_id)).mul
        huc).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hε _)]
    exact mul_le_mul_of_nonneg_left (hM y (t - ε) hts_mem) (heatK_nonneg hε _)
  have hint_u2 : Integrable (fun y : ℝ => heatK (t - δ) (x - y) * u y δ) := by
    have htd : 0 < t - δ := by linarith
    have hd_mem : δ ∈ Set.Icc 0 T := ⟨le_of_lt hδ, by linarith [ht.2]⟩
    have huc : Continuous (fun y : ℝ => u y δ) :=
      hu_cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hd_mem⟩)
    refine (((integrable_heatK htd).comp_sub_left x).mul_const M).mono'
      ((((heatK_continuous (t - δ)).comp (continuous_const.sub continuous_id)).mul
        huc).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos htd _)]
    exact mul_le_mul_of_nonneg_left (hM y δ hd_mem) (heatK_nonneg htd _)
  have htend1 : Tendsto (fun R : ℝ =>
      ∫ y in (-2 * R)..(2 * R), heatK ε (x - y) * cutoff (y / R) * u y (t - ε))
      atTop (𝓝 (∫ y : ℝ, heatK ε (x - y) * u y (t - ε))) := by
    refine (tendsto_integral_cutoff_mul hint_u1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    rw [← intervalIntegral_cutoff_eq_integral (by linarith)]; congr 1; ext y; ring
  have htend2 : Tendsto (fun R : ℝ =>
      ∫ y in (-2 * R)..(2 * R), heatK (t - δ) (x - y) * cutoff (y / R) * u y δ)
      atTop (𝓝 (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ)) := by
    refine (tendsto_integral_cutoff_mul hint_u2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    rw [← intervalIntegral_cutoff_eq_integral (by linarith)]; congr 1; ext y; ring
  have htend3 : Tendsto (fun R : ℝ =>
      ∫ s in δ..(t - ε), ∫ y in (-2 * R)..(2 * R),
        heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s))
      atTop (𝓝 (∫ s in δ..(t - ε), G s)) := by
    have hrew : ∀ R : ℝ, (∫ s in δ..(t - ε), ∫ y in (-2 * R)..(2 * R),
          heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) =
        ∫ s in Set.Ioc δ (t - ε), ∫ y in (-2 * R)..(2 * R),
          heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s) :=
      fun R => intervalIntegral.integral_of_le (le_of_lt hδe)
    simp_rw [hrew, intervalIntegral.integral_of_le (le_of_lt hδe)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hδe)).mp
        (duhamel_Kf_box_int hu_cont x ht hδ hε hδe (by linarith))).aestronglyMeasurable
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hRpos : 0 < R := by linarith
      have hs_Ioo : s ∈ Set.Ioo 0 t := ⟨lt_of_lt_of_le hδ (le_of_lt hs.1), by linarith [hs.2]⟩
      have hts : 0 < t - s := sub_pos.mpr hs_Ioo.2
      have hK_shift : ∫ y : ℝ, heatK (t - s) (x - y) = 1 := by
        rw [integral_sub_left_eq_self (fun z => heatK (t - s) z) volume x, integral_heatK hts]
      have heq_y : (∫ y in (-2 * R)..(2 * R),
          heatK (t - s) (x - y) * cutoff (y / R) * fFun (u y s)) =
          ∫ y : ℝ, cutoff (y / R) * (heatK (t - s) (x - y) * fFun (u y s)) := by
        rw [← intervalIntegral_cutoff_eq_integral hRpos]; congr 1; ext y; ring
      rw [heq_y, Real.norm_eq_abs]
      have hint_cut : Integrable (fun y : ℝ =>
          cutoff (y / R) * (heatK (t - s) (x - y) * fFun (u y s))) :=
        (duhamel_Kf_int_y hu_cont x ht hs_Ioo).norm.mono'
          ((cutoff_continuous.comp (continuous_id.div_const R)).aestronglyMeasurable.mul
            (duhamel_Kf_int_y hu_cont x ht hs_Ioo).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_bounds _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_bounds _).2)
      calc |∫ y : ℝ, cutoff (y / R) * (heatK (t - s) (x - y) * fFun (u y s))|
          ≤ ∫ y : ℝ, |cutoff (y / R) * (heatK (t - s) (x - y) * fFun (u y s))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, heatK (t - s) (x - y) * 2 := by
            refine integral_mono hint_cut.abs
              (((integrable_heatK hts).comp_sub_left x).mul_const 2) fun y => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_bounds _).1,
                abs_of_pos (heatK_pos hts _),
                abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds (u y s)).1)]
            calc cutoff (y / R) * (heatK (t - s) (x - y) * fFun (u y s))
                ≤ 1 * (heatK (t - s) (x - y) * 2) :=
                  mul_le_mul (cutoff_bounds _).2
                    (mul_le_mul_of_nonneg_left (fFun_bounds (u y s)).2 (heatK_nonneg hts _))
                    (mul_nonneg (heatK_nonneg hts _)
                      (le_trans zero_le_one (fFun_bounds _).1)) zero_le_one
              _ = heatK (t - s) (x - y) * 2 := one_mul _
        _ = 2 := by rw [integral_mul_const, hK_shift, one_mul]
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_Ioo : s ∈ Set.Ioo 0 t := ⟨lt_of_lt_of_le hδ (le_of_lt hs.1), by linarith [hs.2]⟩
      refine (tendsto_integral_cutoff_mul (duhamel_Kf_int_y hu_cont x ht hs_Ioo)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      rw [← intervalIntegral_cutoff_eq_integral (by linarith)]; congr 1; ext y; ring
  have htend_lhs := ((htend1.sub htend2).sub htend3).abs
  have htend_rhs : Tendsto (fun R : ℝ =>
      (t - ε - δ) * M * (8 / (R * Real.sqrt ε) + 15 / R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => 8 / (R * Real.sqrt ε)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ => R * Real.sqrt ε) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (Real.sqrt_pos.mpr hε) tendsto_id
      simpa using tendsto_const_nhds.div_atTop hmul
    have h2 : Tendsto (fun R : ℝ => 15 / R ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    simpa using (h1.add h2).const_mul ((t - ε - δ) * M)
  have hle0 : |(∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) -
      (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) - (∫ s in δ..(t - ε), G s)| ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun R hR =>
        duhamel_cutoff_bound hM hu_cont hut_cont hux_cont huxx_cont hut hux huxx hpde
          x ht hδ hε hδe hR)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Integrability of the Duhamel nonlinear term `s ↦ ∫ y, K(t - s, x - y) f(u(y, s))`. -/
lemma duhamel_G_int {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    IntervalIntegrable (fun s => ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)) volume 0 t := by
  let G : ℝ → ℝ := fun s => ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht.1)]
  have hG_aesm_sub : ∀ k : ℕ,
      AEStronglyMeasurable G
        (volume.restrict (Set.Ioc (t / (k + 3 : ℝ)) (t - t / (k + 3 : ℝ)))) := by
    intro k
    have hk_pos : (0 : ℝ) < (k + 3 : ℝ) := by positivity
    have hδk : 0 < t / (k + 3 : ℝ) := div_pos ht.1 hk_pos
    have hδe : t / (k + 3 : ℝ) < t - t / (k + 3 : ℝ) := by
      have : 2 * (t / (k + 3 : ℝ)) < t := by
        rw [mul_div_assoc', div_lt_iff₀ hk_pos]; nlinarith [ht.1]
      linarith
    refine aestronglyMeasurable_of_tendsto_ae (f := fun (n : ℕ) s =>
      ∫ y in (-2 * ((n : ℝ) + 1))..(2 * ((n : ℝ) + 1)),
        heatK (t - s) (x - y) * cutoff (y / ((n : ℝ) + 1)) * fFun (u y s))
      atTop (fun n => ?_) ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hδe)).mp
        (duhamel_Kf_box_int hu_cont x ht hδk hδk hδe
          (by positivity : (0 : ℝ) < (n : ℝ) + 1))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_Ioo : s ∈ Set.Ioo 0 t := ⟨lt_of_lt_of_le hδk (le_of_lt hs.1), by linarith [hs.2]⟩
      have hcomp : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine ((tendsto_integral_cutoff_mul (duhamel_Kf_int_y hu_cont x ht hs_Ioo)).comp hcomp).congr
        fun n => ?_
      dsimp only [Function.comp_apply]
      rw [← intervalIntegral_cutoff_eq_integral (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      congr 1; ext y; ring
  have hae_Ioo : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), s ∈ Set.Ioo 0 t := by
    have h1 := ae_restrict_mem (μ := volume) (s := Set.Ioc 0 t) measurableSet_Ioc
    have h2 : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), s ≠ t := by
      rw [ae_iff]; simp only [not_not]
      change (volume.restrict (Set.Ioc 0 t)) {t} = 0
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t)
    filter_upwards [h1, h2] with s hs hne
    exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  have hG_aesm : AEStronglyMeasurable G (volume.restrict (Set.Ioc 0 t)) := by
    let indG : ℕ → ℝ → ℝ := fun k =>
      Set.indicator (Set.Ioc (t / (k + 3 : ℝ)) (t - t / (k + 3 : ℝ))) G
    refine aestronglyMeasurable_of_tendsto_ae (f := indG) (atTop : Filter ℕ) (fun k => ?_) ?_
    · have hsub : Set.Ioc (t / (k + 3 : ℝ)) (t - t / (k + 3 : ℝ)) ⊆ Set.Ioc 0 t := by
        intro s hs
        have hδk : 0 < t / (k + 3 : ℝ) := div_pos ht.1 (by positivity)
        exact ⟨lt_of_lt_of_le hδk (le_of_lt hs.1), by linarith [hs.2]⟩
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      exact hG_aesm_sub k
    · filter_upwards [hae_Ioo] with s hs
      have hev : ∀ᶠ k : ℕ in atTop, indG k s = G s := by
        obtain ⟨K, hK⟩ := exists_nat_gt (max (t / s) (t / (t - s)))
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have hk_pos : (0 : ℝ) < (k + 3 : ℝ) := by positivity
        have hk_gt : max (t / s) (t / (t - s)) < (k + 3 : ℝ) := by
          have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
        have h1 : t / (k + 3 : ℝ) < s := by
          rw [div_lt_iff₀ hk_pos]
          have := (div_lt_iff₀ hs.1).mp (lt_of_le_of_lt (le_max_left _ _) hk_gt)
          linarith
        have h2 : s ≤ t - t / (k + 3 : ℝ) := by
          have : t / (k + 3 : ℝ) < t - s := by
            rw [div_lt_iff₀ hk_pos]
            have := (div_lt_iff₀ (sub_pos.mpr hs.2)).mp (lt_of_le_of_lt (le_max_right _ _) hk_gt)
            linarith
          linarith
        exact Set.indicator_of_mem (s := Set.Ioc (t / (k + 3 : ℝ)) (t - t / (k + 3 : ℝ))) ⟨h1, h2⟩ G
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hG_aesm ?_
  filter_upwards [hae_Ioo] with s hs
  rw [Real.norm_eq_abs]
  exact duhamel_G_abs_le hu_cont x ht hs

/-- Duhamel representation formula for any bounded classical solution of `u_t - u_{xx} = f(u)`. -/
lemma duhamel_formula {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    u x t = (∫ y : ℝ, heatK t (x - y) * u0Fun y) +
      ∫ s in (0 : ℝ)..t, ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s) := by
  have ⟨⟨M, hM⟩, hu_cont, hu0, _⟩ := hsol
  let G : ℝ → ℝ := fun s => ∫ y : ℝ, heatK (t - s) (x - y) * fFun (u y s)
  have hG_int : IntervalIntegrable G volume 0 t := duhamel_G_int hu_cont x ht
  have hstep2 : ∀ δ : ℝ, 0 < δ → δ < t / 2 →
      u x t - (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) = ∫ s in δ..t, G s := by
    intro δ hδ hδt
    have hlhs : Tendsto (fun ε : ℝ =>
        (∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) -
        (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ)) (𝓝[>] 0)
        (𝓝 (u x t - ∫ y : ℝ, heatK (t - δ) (x - y) * u y δ)) :=
      (heatK_approx_identity hM hu_cont x ht).sub tendsto_const_nhds
    have hrhs : Tendsto (fun ε : ℝ => ∫ s in δ..(t - ε), G s) (𝓝[>] 0)
        (𝓝 (∫ s in δ..t, G s)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos ht.1) (show 0 < η / 3 by positivity))]
        with ε ⟨hε0, hε_lt⟩
      have hε_t : ε < t / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_η : ε < η / 3 := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have hδe : δ < t - ε := by linarith
      have hsub1 : IntervalIntegrable G volume δ (t - ε) :=
        hG_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hδe), Set.uIcc_of_le (le_of_lt ht.1)]
                            exact Set.Icc_subset_Icc (le_of_lt hδ) (by linarith))
      have hsub2 : IntervalIntegrable G volume (t - ε) t :=
        hG_int.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (le_of_lt ht.1)]
                            exact Set.Icc_subset_Icc (by linarith) le_rfl)
      have hdiff : (∫ s in δ..(t - ε), G s) - (∫ s in δ..t, G s) =
          -(∫ s in (t - ε)..t, G s) := by
        have := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2; linarith
      rw [Real.dist_eq, hdiff, abs_neg]
      have hbd : ∀ s ∈ Set.uIoc (t - ε) t, ‖G s‖ ≤ 2 := by
        intro s hs; rw [Set.uIoc_of_le (by linarith)] at hs
        by_cases hst : s = t
        · subst hst; simp [G, heatK]
        · rw [Real.norm_eq_abs]
          exact duhamel_G_abs_le hu_cont x ht ⟨by linarith [hs.1], lt_of_le_of_ne hs.2 hst⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, show t - (t - ε) = ε by ring, abs_of_pos hε0] at hnorm
      linarith
    have heq_ev : (fun ε : ℝ =>
        (∫ y : ℝ, heatK ε (x - y) * u y (t - ε)) -
        (∫ y : ℝ, heatK (t - δ) (x - y) * u y δ)) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => ∫ s in δ..(t - ε), G s) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos ht.1)] with ε ⟨hε0, hεt⟩
      exact duhamel_step1 hsol x ht hδ hε0 (by linarith)
    exact tendsto_nhds_unique (hlhs.congr' heq_ev) hrhs
  have hlhs2 : Tendsto (fun δ : ℝ => u x t - ∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) (𝓝[>] 0)
      (𝓝 (u x t - ∫ y : ℝ, heatK t (x - y) * u0Fun y)) :=
    tendsto_const_nhds.sub (heatK_initial_limit hM hu_cont hu0 x ht)
  have hrhs2 : Tendsto (fun δ : ℝ => ∫ s in δ..t, G s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, G s)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos ht.1) (show 0 < η / 3 by positivity))]
      with δ ⟨hδ0, hδ_lt⟩
    have hδ_t : δ < t / 2 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_η : δ < η / 3 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    have hsub1 : IntervalIntegrable G volume 0 δ :=
      hG_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hδ0), Set.uIcc_of_le (le_of_lt ht.1)]
                          exact Set.Icc_subset_Icc le_rfl (by linarith))
    have hsub2 : IntervalIntegrable G volume δ t :=
      hG_int.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (le_of_lt ht.1)]
                          exact Set.Icc_subset_Icc (le_of_lt hδ0) le_rfl)
    have hdiff : (∫ s in δ..t, G s) - (∫ s in (0 : ℝ)..t, G s) = -(∫ s in (0 : ℝ)..δ, G s) := by
      have := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2; linarith
    rw [Real.dist_eq, hdiff, abs_neg]
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) δ, ‖G s‖ ≤ 2 := by
      intro s hs; rw [Set.uIoc_of_le (le_of_lt hδ0)] at hs
      rw [Real.norm_eq_abs]
      exact duhamel_G_abs_le hu_cont x ht ⟨hs.1, by linarith [hs.2]⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ0] at hnorm
    linarith
  have heq_ev2 : (fun δ : ℝ => u x t - ∫ y : ℝ, heatK (t - δ) (x - y) * u y δ) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ => ∫ s in δ..t, G s) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht.1)] with δ ⟨hδ0, hδt⟩
    exact hstep2 δ hδ0 hδt
  have hfinal := tendsto_nhds_unique (hlhs2.congr' heq_ev2) hrhs2
  linarith

/-! ### Section 5: Rational crossing with `u_t > 5, u_{xx} > 3` and local 2D Taylor bound -/

lemma sigmaSeq_sq_le_ampSeq {m : ℕ} (hm : 2 ≤ m) :
    sigmaSeq m ^ 2 ≤ (1 / 10000 : ℝ) * ampSeq m := by
  unfold sigmaSeq ampSeq
  rw [← pow_mul]
  have hexp : m + 5 ≤ (m + 1) ^ 2 * 2 := by nlinarith
  have h1 : ((10 : ℝ)⁻¹) ^ ((m + 1) ^ 2 * 2) ≤ ((10 : ℝ)⁻¹) ^ (m + 5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have h2 : ((10 : ℝ)⁻¹) ^ (m + 5) = ((10 : ℝ)⁻¹) ^ 4 * ((10 : ℝ)⁻¹) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : ((10 : ℝ)⁻¹) ^ (m + 1) ≤ ((2 : ℝ)⁻¹) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (m + 1)
  have h4 : ((10 : ℝ)⁻¹) ^ 4 = (1 / 10000 : ℝ) := by norm_num
  calc ((10 : ℝ)⁻¹) ^ ((m + 1) ^ 2 * 2)
      ≤ ((10 : ℝ)⁻¹) ^ (m + 5) := h1
    _ = (1 / 10000 : ℝ) * ((10 : ℝ)⁻¹) ^ (m + 1) := by rw [h2, h4]
    _ ≤ (1 / 10000 : ℝ) * ((2 : ℝ)⁻¹) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)

lemma exists_rational_crossing {T : ℝ} (hT : 0 < T) {u ut ux uxx : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hut : ∀ x t : ℝ, t ∈ Set.Ioc 0 T →
      HasDerivWithinAt (fun s => u x s) (ut x t) (Set.Ioc 0 T) t)
    (hux : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => u y t) (ux x t) x)
    (hpde : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → ut x t - uxx x t = fFun (u x t)) :
    ∃ (m : ℕ) (t₀ : ℝ), t₀ ∈ Set.Ioo 0 T ∧
      u 0 t₀ = qSeq m ∧ ux 0 t₀ = 0 ∧ 5 < ut 0 t₀ ∧ 3 < uxx 0 t₀ := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hT (show (10 : ℝ)⁻¹ < 1 by norm_num)
  set k := K + 1
  set t₂ := sigmaSeq (2 * k) ^ 2
  set t₁ := sigmaSeq (2 * k + 1) ^ 2
  have ht₁_pos : 0 < t₁ := sq_pos_of_pos (sigmaSeq_pos _)
  have ht₂_pos : 0 < t₂ := sq_pos_of_pos (sigmaSeq_pos _)
  have ht₁_lt_t₂ : t₁ < t₂ := by
    dsimp [t₁, t₂, sigmaSeq]
    rw [← pow_mul, ← pow_mul]
    have hlt : (2 * k + 1) ^ 2 * 2 < (2 * k + 1 + 1) ^ 2 * 2 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by norm_num)
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
  have ht₂_lt_T : t₂ < T := by
    dsimp [t₂, sigmaSeq]
    rw [← pow_mul]
    have hexp : K ≤ (2 * k + 1) ^ 2 * 2 := by dsimp [k]; nlinarith
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp) hK
  have h2k_ge : 2 ≤ 2 * k := by dsimp [k]; omega
  have h2k1_ge : 2 ≤ 2 * k + 1 := by dsimp [k]; omega
  -- Bound Duhamel nonlinear term at x = 0 for any t ∈ (0, T)
  have hnl_bd : ∀ t : ℝ, t ∈ Set.Ioc 0 T →
      |∫ s in (0 : ℝ)..t, ∫ y : ℝ, heatK (t - s) (0 - y) * fFun (u y s)| ≤ 2 * t := by
    intro t ht
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖∫ y : ℝ, heatK (t - s) (0 - y) * fFun (u y s)‖ ≤ 2 := by
      intro s hs
      rw [Set.uIoc_of_le (le_of_lt ht.1)] at hs
      by_cases hst : s = t
      · subst hst; simp [heatK]
      · rw [Real.norm_eq_abs]
        exact duhamel_G_abs_le hu_cont 0 ht ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] at hnorm
    exact hnorm
  -- u(0, t₂) ≥ (1/10) * ampSeq (2k) and u(0, t₁) ≤ -(1/10) * ampSeq (2k + 1) < 0
  have hu2 : (1 / 10 : ℝ) * ampSeq (2 * k) ≤ u 0 t₂ := by
    have hduh := duhamel_formula hsol 0 ⟨ht₂_pos, le_of_lt ht₂_lt_T⟩
    have hosc := heatK_u0_oscillation (2 * k)
    have heven_pow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [heven_pow, one_mul] at hosc
    have hnl := (abs_le.mp (hnl_bd t₂ ⟨ht₂_pos, le_of_lt ht₂_lt_T⟩)).1
    have ht2_le := sigmaSeq_sq_le_ampSeq h2k_ge
    have hzero : (fun y : ℝ => heatK t₂ (0 - y) * u0Fun y) =
        fun y => heatK t₂ (-y) * u0Fun y := by ext y; rw [zero_sub]
    rw [hzero] at hduh
    linarith [ampSeq_pos (2 * k)]
  have hu1 : u 0 t₁ ≤ 0 := by
    have hduh := duhamel_formula hsol 0 ⟨ht₁_pos, le_of_lt (lt_trans ht₁_lt_t₂ ht₂_lt_T)⟩
    have hosc := heatK_u0_oscillation (2 * k + 1)
    have hodd_pow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hodd_pow, neg_one_mul] at hosc
    have hnl := (abs_le.mp (hnl_bd t₁ ⟨ht₁_pos, le_of_lt (lt_trans ht₁_lt_t₂ ht₂_lt_T)⟩)).2
    have ht1_le := sigmaSeq_sq_le_ampSeq h2k1_ge
    have hzero : (fun y : ℝ => heatK t₁ (0 - y) * u0Fun y) =
        fun y => heatK t₁ (-y) * u0Fun y := by ext y; rw [zero_sub]
    rw [hzero] at hduh
    linarith [ampSeq_pos (2 * k + 1)]
  -- Average slope on [t₁, t₂] exceeds 10
  have hslope_gt : 10 < (u 0 t₂ - u 0 t₁) / (t₂ - t₁) := by
    rw [lt_div_iff₀ (sub_pos.mpr ht₁_lt_t₂)]
    have ht2_le := sigmaSeq_sq_le_ampSeq h2k_ge
    have hamp := ampSeq_pos (2 * k)
    linarith
  -- MVT gives t_mid ∈ (t₁, t₂) with ut 0 t_mid > 10
  have hu_t_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) T, HasDerivAt (fun τ => u 0 τ) (ut 0 s) s := by
    intro s hs
    exact (hut 0 s ⟨hs.1, le_of_lt hs.2⟩).hasDerivAt (Ioc_mem_nhds hs.1 hs.2)
  have hu_t_cont_Icc : ContinuousOn (fun τ => u 0 τ) (Set.Icc t₁ t₂) := by
    refine hu_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn ?_
    intro s hs
    exact ⟨trivial, le_trans (le_of_lt ht₁_pos) hs.1, le_trans hs.2 (le_of_lt ht₂_lt_T)⟩
  obtain ⟨t_mid, ht_mid, hmvt⟩ := exists_hasDerivAt_eq_slope (fun τ => u 0 τ) (fun τ => ut 0 τ)
    ht₁_lt_t₂ hu_t_cont_Icc
    (fun s hs => hu_t_deriv s ⟨lt_trans ht₁_pos hs.1, lt_trans hs.2 ht₂_lt_T⟩)
  have ht_mid_Ioo : t_mid ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_trans ht₁_pos ht_mid.1, lt_trans ht_mid.2 ht₂_lt_T⟩
  have hut_mid : 5 < ut 0 t_mid := by linarith
  -- Continuity of s ↦ ut 0 s at t_mid gives a neighborhood [t_mid - η, t_mid + η] ⊂ (0, T)
  -- where ut 0 s > 5
  have hut_c : ContinuousAt (fun s => ut 0 s) t_mid := by
    have hslice : ContinuousAt (fun s : ℝ => ((0 : ℝ), s)) t_mid :=
      continuousAt_const.prodMk continuousAt_id
    have hnhds : Set.univ ×ˢ Set.Ioc (0 : ℝ) T ∈ 𝓝 ((0 : ℝ), t_mid) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem (Ioc_mem_nhds ht_mid_Ioo.1 ht_mid_Ioo.2)
    exact (hut_cont.continuousAt hnhds).comp hslice
  have hev_gt : ∀ᶠ s in 𝓝 t_mid, 5 < ut 0 s := hut_c.eventually (lt_mem_nhds hut_mid)
  rw [Metric.eventually_nhds_iff] at hev_gt
  obtain ⟨r, hr_pos, hr_prop⟩ := hev_gt
  set η := min (r / 2) (min (t_mid / 2) ((T - t_mid) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hr_pos)
    (lt_min (half_pos ht_mid_Ioo.1) (half_pos (sub_pos.mpr ht_mid_Ioo.2)))
  have hsub_Ioo : ∀ s ∈ Set.Icc (t_mid - η) (t_mid + η), s ∈ Set.Ioo (0 : ℝ) T ∧ 5 < ut 0 s := by
    intro s hs
    have hη_r : η ≤ r / 2 := min_le_left _ _
    have hη_0 : η ≤ t_mid / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_T : η ≤ (T - t_mid) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    apply hr_prop
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  -- u(0, t_mid - η) < u(0, t_mid + η) by MVT
  have hu_inc : u 0 (t_mid - η) < u 0 (t_mid + η) := by
    have hcont_sub : ContinuousOn (fun τ => u 0 τ) (Set.Icc (t_mid - η) (t_mid + η)) := by
      refine hu_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn ?_
      intro s hs
      have hI := (hsub_Ioo s hs).1
      exact ⟨trivial, le_of_lt hI.1, le_of_lt hI.2⟩
    obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope (fun τ => u 0 τ) (fun τ => ut 0 τ)
      (by linarith : t_mid - η < t_mid + η) hcont_sub
      (fun s hs => hu_t_deriv s (hsub_Ioo s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).1)
    have hξ5 : 5 < ut 0 ξ := (hsub_Ioo ξ ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩).2
    rw [hm, lt_div_iff₀ (by linarith : 0 < (t_mid + η) - (t_mid - η))] at hξ5
    linarith
  -- Pick qSeq m ∈ (u(0, t_mid - η), u(0, t_mid + η)) by density, then apply IVT
  obtain ⟨m, hm_mem⟩ := qSeq_dense.exists_mem_open
    (isOpen_Ioo (a := u 0 (t_mid - η)) (b := u 0 (t_mid + η)))
    ⟨(u 0 (t_mid - η) + u 0 (t_mid + η)) / 2, by constructor <;> linarith⟩
  have hcont_sub : ContinuousOn (fun τ => u 0 τ) (Set.Icc (t_mid - η) (t_mid + η)) := by
    refine hu_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn ?_
    intro s hs
    have hI := (hsub_Ioo s hs).1
    exact ⟨trivial, le_of_lt hI.1, le_of_lt hI.2⟩
  have hivt := intermediate_value_Icc (by linarith : t_mid - η ≤ t_mid + η) hcont_sub
    ⟨le_of_lt hm_mem.1, le_of_lt hm_mem.2⟩
  obtain ⟨t₀, ht₀_mem, hu_eq⟩ := hivt
  obtain ⟨ht₀_Ioo, hut_gt⟩ := hsub_Ioo t₀ ht₀_mem
  have hux0 : ux 0 t₀ = 0 :=
    solution_ux_zero (solution_even hsol) hux ⟨ht₀_Ioo.1, le_of_lt ht₀_Ioo.2⟩
  have huxx_gt : 3 < uxx 0 t₀ := by
    have hp := hpde 0 t₀ ⟨ht₀_Ioo.1, le_of_lt ht₀_Ioo.2⟩
    have hf := (fFun_bounds (u 0 t₀)).2
    linarith
  exact ⟨m, t₀, ht₀_Ioo, hu_eq, hux0, hut_gt, huxx_gt⟩

/-- Local 2D Taylor expansion of `u(y, t₀ - τ)` around `(0, t₀)` where `ux 0 t₀ = 0`. -/
lemma solution_local_taylor {T : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ}
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ => ut p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ => uxx p.1 p.2) (Set.univ ×ˢ Set.Ioc 0 T))
    (hut : ∀ x t : ℝ, t ∈ Set.Ioc 0 T →
      HasDerivWithinAt (fun s => u x s) (ut x t) (Set.Ioc 0 T) t)
    (hux : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => u y t) (ux x t) x)
    (huxx : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => ux y t) (uxx x t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) (hux0 : ux 0 t₀ = 0) :
    ∃ r₀ > 0, ∃ δ > 0, δ < t₀ ∧
      ∀ y τ : ℝ, |y| ≤ r₀ → 0 ≤ τ → τ ≤ δ →
        |u y (t₀ - τ) - u 0 t₀ - (-(ut 0 t₀) * τ + (uxx 0 t₀ / 2) * y ^ 2)| ≤
          (1 / 100 : ℝ) * (τ + y ^ 2) := by
  have hnhds : Set.univ ×ˢ Set.Ioc (0 : ℝ) T ∈ 𝓝 ((0 : ℝ), t₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod Filter.univ_mem (Ioc_mem_nhds ht₀.1 ht₀.2)
  have hut_at : ContinuousAt (fun p : ℝ × ℝ => ut p.1 p.2) (0, t₀) := hut_cont.continuousAt hnhds
  have huxx_at : ContinuousAt (fun p : ℝ × ℝ => uxx p.1 p.2) (0, t₀) := huxx_cont.continuousAt hnhds
  rw [Metric.continuousAt_iff] at hut_at huxx_at
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hut_at (1 / 100) (by norm_num)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := huxx_at (1 / 100) (by norm_num)
  set r₀ := min (r₁ / 2) (r₂ / 2)
  set δ := min (r₁ / 2) (t₀ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos ht₀.1)
  refine ⟨r₀, hr₀_pos, δ, hδ_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀.1), ?_⟩
  intro y τ hy hτ0 hτδ
  have hy_r1 : |y| < r₁ :=
    lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
  have hy_r2 : |y| < r₂ :=
    lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos))
  have hδ_r1 : δ < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
  have hδ_t0 : δ ≤ t₀ / 2 := min_le_right _ _
  -- Time increment bound: |u y (t₀ - τ) - u y t₀ + ut 0 t₀ * τ| ≤ (1/100) * τ
  have htime : |u y (t₀ - τ) - u y t₀ - (-(ut 0 t₀) * τ)| ≤ (1 / 100 : ℝ) * τ := by
    by_cases hτ_eq : τ = 0
    · subst hτ_eq; simp
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_eq)
      have hderiv_s : ∀ s ∈ Set.Icc (t₀ - τ) t₀, HasDerivAt (fun σ => u y σ) (ut y s) s := by
        intro s hs
        have hs0 : 0 < s := by linarith [hs.1, ht₀.1]
        have hsT : s < T := lt_of_le_of_lt hs.2 ht₀.2
        exact (hut y s ⟨hs0, le_of_lt hsT⟩).hasDerivAt (Ioc_mem_nhds hs0 hsT)
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun σ => u y σ) (fun σ => ut y σ)
        (by linarith : t₀ - τ < t₀)
        (fun s hs => (hderiv_s s hs).continuousAt.continuousWithinAt)
        (fun s hs => hderiv_s s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      have hdiff_t : u y t₀ - u y (t₀ - τ) = ut y ξ * τ := by
        have hden : t₀ - (t₀ - τ) = τ := by ring
        rw [hden, eq_div_iff (ne_of_gt hτ_pos)] at hmvt
        exact hmvt.symm
      have hdist : dist (y, ξ) (0, t₀) < r₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        refine max_lt hy_r1 ?_
        rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2]
      have hut_err : |ut y ξ - ut 0 t₀| < 1 / 100 := by simpa [Real.dist_eq] using hr₁ hdist
      have heq : u y (t₀ - τ) - u y t₀ - (-(ut 0 t₀) * τ) = -(ut y ξ - ut 0 t₀) * τ := by
        linarith
      rw [heq, abs_mul, abs_neg, abs_of_pos hτ_pos]
      nlinarith
  -- Space increment bound via two applications of 1D MVT:
  -- |u y t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * y²| ≤ (1/100) * y²
  have hspace : |u y t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * y ^ 2| ≤ (1 / 100 : ℝ) * y ^ 2 := by
    let h : ℝ → ℝ := fun z => u z t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * z ^ 2
    let h' : ℝ → ℝ := fun z => ux z t₀ - uxx 0 t₀ * z
    let h'' : ℝ → ℝ := fun z => uxx z t₀ - uxx 0 t₀
    have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀.1, le_of_lt ht₀.2⟩
    have hh_deriv : ∀ z, HasDerivAt h (h' z) z := by
      intro z
      have hsq : HasDerivAt (fun w : ℝ => (uxx 0 t₀ / 2) * w ^ 2) (uxx 0 t₀ * z) z := by
        have hp : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
          have := hasDerivAt_pow 2 z; rwa [Nat.cast_ofNat, pow_one] at this
        have hm := hp.const_mul (uxx 0 t₀ / 2)
        have hdeq : uxx 0 t₀ / 2 * (2 * z) = uxx 0 t₀ * z := by ring
        rw [hdeq] at hm; exact hm
      have hsub := ((hux z t₀ ht₀_Ioc).sub (hasDerivAt_const z (u 0 t₀))).sub hsq
      have hdeq : ux z t₀ - 0 - uxx 0 t₀ * z = h' z := by dsimp [h']; ring
      rw [hdeq] at hsub; exact hsub
    have hh'_deriv : ∀ z, HasDerivAt h' (h'' z) z := by
      intro z
      have hlin : HasDerivAt (fun w : ℝ => uxx 0 t₀ * w) (uxx 0 t₀) z := by
        have := (hasDerivAt_id z).const_mul (uxx 0 t₀); rwa [mul_one] at this
      exact (huxx z t₀ ht₀_Ioc).sub hlin
    have hh''_bd : ∀ z, |z| ≤ |y| → |h'' z| ≤ 1 / 100 := by
      intro z hz
      have hdist : dist (z, t₀) (0, t₀) < r₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
        exact max_lt (lt_of_le_of_lt hz hy_r2) hr₂_pos
      exact le_of_lt (by simpa [Real.dist_eq, h''] using hr₂ hdist)
    have hh'_bd : ∀ z, |z| ≤ |y| → |h' z| ≤ (1 / 100 : ℝ) * |z| := by
      intro z hz
      have h0 : h' 0 = 0 := by dsimp [h']; rw [hux0, mul_zero, sub_zero]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := h') (f' := h'') (s := Set.Icc (-|y|) |y|)
        (fun w _ => (hh'_deriv w).hasDerivWithinAt)
        (fun w hw => by rw [Real.norm_eq_abs]; exact hh''_bd w (abs_le.mpr hw))
        (convex_Icc (-|y|) |y|)
        (⟨neg_nonpos.mpr (abs_nonneg y), abs_nonneg y⟩) (abs_le.mp hz)
      rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
      exact hmvt
    have hh0 : h 0 = 0 := by dsimp [h]; ring
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := h') (s := Set.Icc (-|y|) |y|)
      (fun w _ => (hh_deriv w).hasDerivWithinAt)
      (fun w hw => by
        rw [Real.norm_eq_abs]
        exact le_trans (hh'_bd w (abs_le.mpr hw))
          (mul_le_mul_of_nonneg_left (abs_le.mpr hw) (by norm_num)))
      (convex_Icc (-|y|) |y|)
      (⟨neg_nonpos.mpr (abs_nonneg y), abs_nonneg y⟩) (abs_le.mp le_rfl)
    rw [hh0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt2
    have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    calc |h y| ≤ (1 / 100 : ℝ) * |y| * |y| := hmvt2
      _ = (1 / 100 : ℝ) * y ^ 2 := by rw [mul_assoc, hsq]
  have hsplit : u y (t₀ - τ) - u 0 t₀ - (-(ut 0 t₀) * τ + (uxx 0 t₀ / 2) * y ^ 2) =
      (u y (t₀ - τ) - u y t₀ - (-(ut 0 t₀) * τ)) +
      (u y t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * y ^ 2) := by ring
  rw [hsplit]
  calc |(u y (t₀ - τ) - u y t₀ - (-(ut 0 t₀) * τ)) +
        (u y t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * y ^ 2)|
      ≤ |u y (t₀ - τ) - u y t₀ - (-(ut 0 t₀) * τ)| +
        |u y t₀ - u 0 t₀ - (uxx 0 t₀ / 2) * y ^ 2| := abs_add_le _ _
    _ ≤ (1 / 100 : ℝ) * τ + (1 / 100 : ℝ) * y ^ 2 := add_le_add htime hspace
    _ = (1 / 100 : ℝ) * (τ + y ^ 2) := by ring

/-! ### Section 6: Symmetric second-difference blow-up and contradiction -/

/-- Symmetric second difference at `0`. -/
noncomputable def symDiff2 (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  (g h + g (-h) - 2 * g 0) / h ^ 2

/-- Symmetric second difference of `x ↦ heatK τ (x - y)` at `x = 0`. -/
noncomputable def symDiff2K (τ h y : ℝ) : ℝ :=
  (heatK τ (h - y) + heatK τ (-h - y) - 2 * heatK τ (-y)) / h ^ 2

lemma symDiff2K_eq_even (τ h y : ℝ) :
    symDiff2K τ h y = (heatK τ (y + h) + heatK τ (y - h) - 2 * heatK τ y) / h ^ 2 := by
  unfold symDiff2K
  have h1 : heatK τ (h - y) = heatK τ (y - h) := by
    rw [← heatK_neg τ (h - y)]; congr 1; ring
  have h2 : heatK τ (-h - y) = heatK τ (y + h) := by
    rw [← heatK_neg τ (-h - y)]; congr 1; ring
  rw [h1, h2, heatK_neg]
  ring

lemma symDiff2_lower_bound {T : ℝ} {u ux uxx : ℝ → ℝ → ℝ}
    (heven : ∀ x t : ℝ, t ∈ Set.Icc 0 T → u (-x) t = u x t)
    (hux : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => u y t) (ux x t) x)
    (huxx : ∀ x t : ℝ, t ∈ Set.Ioc 0 T → HasDerivAt (fun y => ux y t) (uxx x t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) (hux0 : ux 0 t₀ = 0) :
    ∃ h₁ > 0, ∀ h : ℝ, 0 < h → h < h₁ → uxx 0 t₀ - 1 ≤ symDiff2 (fun x => u x t₀) h := by
  have hslope := (huxx 0 t₀ ht₀).tendsto_slope_zero_right
  have hev := hslope.eventually (lt_mem_nhds (show uxx 0 t₀ - 1 < uxx 0 t₀ by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨h₁, hh₁_pos, hh₁⟩ := hev
  refine ⟨h₁, hh₁_pos, fun h hh0 hh1 => ?_⟩
  let q : ℝ → ℝ := fun z => u z t₀ - u 0 t₀ - ((uxx 0 t₀ - 1) / 2) * z ^ 2
  let q' : ℝ → ℝ := fun z => ux z t₀ - (uxx 0 t₀ - 1) * z
  have hq_deriv : ∀ z, HasDerivAt q (q' z) z := by
    intro z
    have hsq : HasDerivAt (fun w : ℝ => ((uxx 0 t₀ - 1) / 2) * w ^ 2) ((uxx 0 t₀ - 1) * z) z := by
      have hp : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
        have := hasDerivAt_pow 2 z; rwa [Nat.cast_ofNat, pow_one] at this
      have hm := hp.const_mul ((uxx 0 t₀ - 1) / 2)
      have hdeq : (uxx 0 t₀ - 1) / 2 * (2 * z) = (uxx 0 t₀ - 1) * z := by ring
      rw [hdeq] at hm; exact hm
    have hsub := ((hux z t₀ ht₀).sub (hasDerivAt_const z (u 0 t₀))).sub hsq
    have hdeq : ux z t₀ - 0 - (uxx 0 t₀ - 1) * z = q' z := by dsimp [q']; ring
    rw [hdeq] at hsub; exact hsub
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope q q' hh0
    (fun z _ => (hq_deriv z).continuousAt.continuousWithinAt) (fun z _ => hq_deriv z)
  have hξ_ball : dist ξ 0 < h₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact lt_trans hξ.2 hh1
  have hval := hh₁ hξ_ball hξ.1
  simp only [smul_eq_mul, zero_add, hux0, sub_zero] at hval
  have hq'_nonneg : 0 ≤ q' ξ := by
    dsimp [q']
    have := (mul_lt_mul_iff_of_pos_left hξ.1).mpr hval
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hξ.1), one_mul] at this
    linarith
  have hq0 : q 0 = 0 := by dsimp [q]; ring
  rw [hq0, sub_zero, sub_zero] at hmvt
  have hqh : 0 ≤ q h := by
    have := (div_nonneg_iff.mp (hmvt ▸ hq'_nonneg)).resolve_right (fun hc => by linarith [hc.2])
    exact this.1
  unfold symDiff2
  dsimp only
  rw [heven h t₀ ⟨le_of_lt ht₀.1, ht₀.2⟩, le_div_iff₀ (sq_pos_of_pos hh0)]
  dsimp [q] at hqh
  linarith

/-- Elementary bound `s² * exp(-s/2) ≤ 16` for `s ≥ 0`. -/
lemma sq_mul_exp_neg_half_le {s : ℝ} (hs : 0 ≤ s) : s ^ 2 * Real.exp (-(s / 2)) ≤ 16 := by
  have h1 : 1 + s / 4 ≤ Real.exp (s / 4) := by
    simpa [add_comm] using Real.add_one_le_exp (s / 4)
  have h2 : s / 4 ≤ Real.exp (s / 4) := by linarith
  have hsq : (s / 4) ^ 2 ≤ (Real.exp (s / 4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have hexp2 : (Real.exp (s / 4)) ^ 2 = Real.exp (s / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2] at hsq
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma heatK_eq_sqrt2_mul_heatK2 {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    heatK τ y = Real.sqrt 2 * Real.exp (-(y ^ 2 / (4 * τ) / 2)) * heatK (2 * τ) y := by
  unfold heatK
  have hsq2 : Real.sqrt (4 * Real.pi * (2 * τ)) =
      Real.sqrt 2 * Real.sqrt (4 * Real.pi * τ) := by
    rw [show 4 * Real.pi * (2 * τ) = 2 * (4 * Real.pi * τ) by ring, Real.sqrt_mul (by norm_num)]
  have hexp : Real.exp (-y ^ 2 / (4 * τ)) =
      Real.exp (-(y ^ 2 / (4 * τ) / 2)) * Real.exp (-y ^ 2 / (4 * (2 * τ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsq2, mul_inv, hexp]
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs2]

lemma heatKyy_abs_le_heatK2 {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    |heatKyy τ y| ≤ (6 / τ) * heatK (2 * τ) y := by
  unfold heatKyy
  rw [abs_mul, abs_of_pos (heatK_pos hτ y), heatK_eq_sqrt2_mul_heatK2 hτ y]
  set s := y ^ 2 / (4 * τ)
  have hs : 0 ≤ s := by positivity
  have hcoef : |y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ (s + 1) / τ := by
    have h1 : y ^ 2 / (4 * τ ^ 2) = s / τ := by dsimp [s]; field_simp [ne_of_gt hτ]
    rw [h1]
    have habs : |s / τ - 1 / (2 * τ)| ≤ s / τ + 1 / (2 * τ) := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h2 : s / τ + 1 / (2 * τ) ≤ (s + 1) / τ := by
      rw [add_div]; linarith [show 1 / (2 * τ) ≤ 1 / τ by
        rw [div_le_div_iff₀ (by positivity) hτ]; linarith]
    exact le_trans habs h2
  have hexp_bd : (s + 1) * Real.exp (-(s / 2)) ≤ 3 := by
    have h1 := mul_exp_neg_half_le_two s
    have h2 : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hK2 : 0 ≤ heatK (2 * τ) y := heatK_nonneg (by positivity) y
  calc |y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)
      ≤ ((s + 1) / τ) * (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (Real.sqrt 2 / τ) * ((s + 1) * Real.exp (-(s / 2))) * heatK (2 * τ) y := by ring
    _ ≤ (2 / τ) * 3 * heatK (2 * τ) y := by
        refine mul_le_mul_of_nonneg_right ?_ hK2
        exact mul_le_mul (div_le_div_of_nonneg_right hs2 (le_of_lt hτ)) hexp_bd
          (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))) (by positivity)
    _ = (6 / τ) * heatK (2 * τ) y := by ring

lemma integrable_abs_heatKyy {τ : ℝ} (hτ : 0 < τ) : Integrable (fun y => |heatKyy τ y|) :=
  ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul (6 / τ)).mono'
    (heatKyy_continuous τ).abs.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]; exact heatKyy_abs_le_heatK2 hτ y)

lemma integral_abs_heatKyy_le {τ : ℝ} (hτ : 0 < τ) : ∫ y : ℝ, |heatKyy τ y| ≤ 6 / τ := by
  calc ∫ y : ℝ, |heatKyy τ y|
      ≤ ∫ y : ℝ, (6 / τ) * heatK (2 * τ) y :=
        integral_mono (integrable_abs_heatKyy hτ)
          ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul _)
          (heatKyy_abs_le_heatK2 hτ)
    _ = (6 / τ) * ∫ y : ℝ, heatK (2 * τ) y := integral_const_mul _ _
    _ = 6 / τ := by rw [integral_heatK (by positivity), mul_one]

lemma heatKyy_mul_tau_add_sq_le {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    (τ + y ^ 2) * |heatKyy τ y| ≤ 150 * heatK (2 * τ) y := by
  unfold heatKyy
  rw [abs_mul, abs_of_pos (heatK_pos hτ y), heatK_eq_sqrt2_mul_heatK2 hτ y]
  set s := y ^ 2 / (4 * τ)
  have hs : 0 ≤ s := by positivity
  have hy2 : y ^ 2 = 4 * τ * s := by dsimp [s]; field_simp [ne_of_gt hτ]
  have hcoef : |y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ (s + 1) / τ := by
    have h1 : y ^ 2 / (4 * τ ^ 2) = s / τ := by dsimp [s]; field_simp [ne_of_gt hτ]
    rw [h1]
    have habs : |s / τ - 1 / (2 * τ)| ≤ s / τ + 1 / (2 * τ) := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h2 : s / τ + 1 / (2 * τ) ≤ (s + 1) / τ := by
      rw [add_div]; linarith [show 1 / (2 * τ) ≤ 1 / τ by
        rw [div_le_div_iff₀ (by positivity) hτ]; linarith]
    exact le_trans habs h2
  have hpoly : (1 + 4 * s) * (s + 1) * Real.exp (-(s / 2)) ≤ 75 := by
    have h1 := mul_exp_neg_half_le_two s
    have h2 := sq_mul_exp_neg_half_le hs
    have h3 : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp : (1 + 4 * s) * (s + 1) * Real.exp (-(s / 2)) =
        4 * (s ^ 2 * Real.exp (-(s / 2))) + 5 * (s * Real.exp (-(s / 2))) +
        Real.exp (-(s / 2)) := by ring
    linarith
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hK2 : 0 ≤ heatK (2 * τ) y := heatK_nonneg (by positivity) y
  have hτ_cancel : (τ + 4 * τ * s) * ((s + 1) / τ) = (1 + 4 * s) * (s + 1) := by
    field_simp [ne_of_gt hτ]
  calc (τ + y ^ 2) * (|y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y))
      ≤ (τ + y ^ 2) * (((s + 1) / τ) *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (by positivity))
          (by positivity)
    _ = (τ + 4 * τ * s) * (((s + 1) / τ) *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)) := by rw [hy2]
    _ = Real.sqrt 2 * ((1 + 4 * s) * (s + 1) * Real.exp (-(s / 2))) * heatK (2 * τ) y := by
        rw [← mul_assoc (τ + 4 * τ * s), hτ_cancel]; ring
    _ ≤ 2 * 75 * heatK (2 * τ) y := by
        refine mul_le_mul_of_nonneg_right ?_ hK2
        exact mul_le_mul hs2 hpoly (by positivity) (by norm_num)
    _ = 150 * heatK (2 * τ) y := by ring

lemma heatKyy_tail_le {τ r₀ : ℝ} (hτ : 0 < τ) (hr₀ : 0 < r₀) {y : ℝ} (hy : r₀ ≤ |y|) :
    |heatKyy τ y| ≤ (144 / r₀ ^ 2) * heatK (2 * τ) y := by
  have hy2_ge : r₀ ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith
  have h1 : 1 ≤ y ^ 2 / r₀ ^ 2 := (one_le_div (sq_pos_of_pos hr₀)).mpr hy2_ge
  have h2 : |heatKyy τ y| ≤ (y ^ 2 / r₀ ^ 2) * |heatKyy τ y| := by
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (heatKyy τ y))
    rwa [one_mul] at this
  have h3 : y ^ 2 * |heatKyy τ y| ≤ 144 * heatK (2 * τ) y := by
    have h4 := heatKyy_mul_tau_add_sq_le hτ y
    -- Better: y² * |heatKyy| ≤ (τ + y²) * |heatKyy| ≤ 150 * heatK(2τ), wait: 150 works!
    -- Or prove directly ≤ 144 * heatK(2τ):
    unfold heatKyy
    rw [abs_mul, abs_of_pos (heatK_pos hτ y), heatK_eq_sqrt2_mul_heatK2 hτ y]
    set s := y ^ 2 / (4 * τ)
    have hs : 0 ≤ s := by positivity
    have hy2 : y ^ 2 = 4 * τ * s := by dsimp [s]; field_simp [ne_of_gt hτ]
    have hcoef : |y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ (s + 1) / τ := by
      have h1' : y ^ 2 / (4 * τ ^ 2) = s / τ := by dsimp [s]; field_simp [ne_of_gt hτ]
      rw [h1']
      have habs : |s / τ - 1 / (2 * τ)| ≤ s / τ + 1 / (2 * τ) := by
        refine le_trans (abs_sub _ _) ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h2' : s / τ + 1 / (2 * τ) ≤ (s + 1) / τ := by
        rw [add_div]; linarith [show 1 / (2 * τ) ≤ 1 / τ by
          rw [div_le_div_iff₀ (by positivity) hτ]; linarith]
      exact le_trans habs h2'
    have hpoly : 4 * s * (s + 1) * Real.exp (-(s / 2)) ≤ 72 := by
      have h1' := mul_exp_neg_half_le_two s
      have h2' := sq_mul_exp_neg_half_le hs
      have hexp : 4 * s * (s + 1) * Real.exp (-(s / 2)) =
          4 * (s ^ 2 * Real.exp (-(s / 2))) + 4 * (s * Real.exp (-(s / 2))) := by ring
      linarith
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hK2 : 0 ≤ heatK (2 * τ) y := heatK_nonneg (by positivity) y
    have hτ_cancel : 4 * τ * s * ((s + 1) / τ) = 4 * s * (s + 1) := by
      field_simp [ne_of_gt hτ]
    calc y ^ 2 * (|y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| *
          (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y))
        ≤ y ^ 2 * (((s + 1) / τ) *
          (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (by positivity))
            (by positivity)
      _ = (4 * τ * s) * (((s + 1) / τ) *
          (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)) := by rw [hy2]
      _ = Real.sqrt 2 * (4 * s * (s + 1) * Real.exp (-(s / 2))) * heatK (2 * τ) y := by
          rw [← mul_assoc (4 * τ * s), hτ_cancel]; ring
      _ ≤ 2 * 72 * heatK (2 * τ) y := by
          refine mul_le_mul_of_nonneg_right ?_ hK2
          exact mul_le_mul hs2 hpoly (by positivity) (by norm_num)
      _ = 144 * heatK (2 * τ) y := by ring
  calc |heatKyy τ y| ≤ (y ^ 2 / r₀ ^ 2) * |heatKyy τ y| := h2
    _ = (y ^ 2 * |heatKyy τ y|) / r₀ ^ 2 := by ring
    _ ≤ (144 * heatK (2 * τ) y) / r₀ ^ 2 := div_le_div_of_nonneg_right h3 (sq_nonneg r₀)
    _ = (144 / r₀ ^ 2) * heatK (2 * τ) y := by ring

/-- Third and fourth spatial derivatives of the heat kernel. -/
noncomputable def heatKyyy (τ y : ℝ) : ℝ :=
  (-(y ^ 3 / (8 * τ ^ 3)) + 3 * y / (4 * τ ^ 2)) * heatK τ y

noncomputable def heatKyyyy (τ y : ℝ) : ℝ :=
  (y ^ 4 / (16 * τ ^ 4) - 3 * y ^ 2 / (4 * τ ^ 3) + 3 / (4 * τ ^ 2)) * heatK τ y

lemma heatKyyyy_continuous (τ : ℝ) : Continuous (heatKyyyy τ) :=
  ((((continuous_pow 4).div_const _).sub
    ((continuous_const.mul (continuous_pow 2)).div_const _)).add
    continuous_const).mul (heatK_continuous τ)

lemma hasDerivAt_heatKyy_y {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun z => heatKyy τ z) (heatKyyy τ y) y := by
  unfold heatKyy heatKyyy
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ))
      (2 * y / (4 * τ ^ 2)) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      have := hasDerivAt_pow 2 y; rwa [Nat.cast_ofNat, pow_one] at this
    have hsub := (hsq.div_const (4 * τ ^ 2)).sub (hasDerivAt_const y (1 / (2 * τ)))
    rwa [sub_zero] at hsub
  have hm := h1.mul (hasDerivAt_heatK_y hτ y)
  have hdeq : 2 * y / (4 * τ ^ 2) * heatK τ y + (y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * heatKy τ y =
      (-(y ^ 3 / (8 * τ ^ 3)) + 3 * y / (4 * τ ^ 2)) * heatK τ y := by
    unfold heatKy; field_simp [ne_of_gt hτ]; ring
  rw [hdeq] at hm; exact hm

lemma hasDerivAt_heatKyyy_y {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    HasDerivAt (fun z => heatKyyy τ z) (heatKyyyy τ y) y := by
  unfold heatKyyy heatKyyyy
  have h1 : HasDerivAt (fun z : ℝ => -(z ^ 3 / (8 * τ ^ 3)) + 3 * z / (4 * τ ^ 2))
      (-(3 * y ^ 2 / (8 * τ ^ 3)) + 3 / (4 * τ ^ 2)) y := by
    have hc : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow 3 y
    have hlin : HasDerivAt (fun z : ℝ => 3 * z) 3 y := by
      have := (hasDerivAt_id y).const_mul (3 : ℝ); rwa [mul_one] at this
    exact ((hc.div_const (8 * τ ^ 3)).neg).add (hlin.div_const (4 * τ ^ 2))
  have hm := h1.mul (hasDerivAt_heatK_y hτ y)
  have hdeq : (-(3 * y ^ 2 / (8 * τ ^ 3)) + 3 / (4 * τ ^ 2)) * heatK τ y +
      (-(y ^ 3 / (8 * τ ^ 3)) + 3 * y / (4 * τ ^ 2)) * heatKy τ y =
      (y ^ 4 / (16 * τ ^ 4) - 3 * y ^ 2 / (4 * τ ^ 3) + 3 / (4 * τ ^ 2)) * heatK τ y := by
    unfold heatKy; field_simp [ne_of_gt hτ]; ring
  rw [hdeq] at hm; exact hm

lemma heatKyyyy_abs_le_heatK2 {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    |heatKyyyy τ y| ≤ (46 / τ ^ 2) * heatK (2 * τ) y := by
  unfold heatKyyyy
  rw [abs_mul, abs_of_pos (heatK_pos hτ y), heatK_eq_sqrt2_mul_heatK2 hτ y]
  set s := y ^ 2 / (4 * τ)
  have hs : 0 ≤ s := by positivity
  have hcoef : |y ^ 4 / (16 * τ ^ 4) - 3 * y ^ 2 / (4 * τ ^ 3) + 3 / (4 * τ ^ 2)| ≤
      (s ^ 2 + 3 * s + 1) / τ ^ 2 := by
    have h1 : y ^ 4 / (16 * τ ^ 4) = s ^ 2 / τ ^ 2 := by
      dsimp [s]; field_simp [ne_of_gt hτ]; ring
    have h2 : 3 * y ^ 2 / (4 * τ ^ 3) = 3 * s / τ ^ 2 := by
      dsimp [s]; field_simp [ne_of_gt hτ]
    rw [h1, h2]
    calc |s ^ 2 / τ ^ 2 - 3 * s / τ ^ 2 + 3 / (4 * τ ^ 2)|
        ≤ |s ^ 2 / τ ^ 2 - 3 * s / τ ^ 2| + |3 / (4 * τ ^ 2)| := abs_add_le _ _
      _ ≤ (|s ^ 2 / τ ^ 2| + |3 * s / τ ^ 2|) + |3 / (4 * τ ^ 2)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = s ^ 2 / τ ^ 2 + 3 * s / τ ^ 2 + 3 / (4 * τ ^ 2) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity)]
      _ ≤ (s ^ 2 + 3 * s + 1) / τ ^ 2 := by
          have h34 : 3 / (4 * τ ^ 2) ≤ 1 / τ ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hτ]
          have : (s ^ 2 + 3 * s + 1) / τ ^ 2 = s ^ 2 / τ ^ 2 + 3 * s / τ ^ 2 + 1 / τ ^ 2 := by ring
          linarith
  have hexp_bd : (s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2)) ≤ 23 := by
    have h1 := mul_exp_neg_half_le_two s
    have h2 := sq_mul_exp_neg_half_le hs
    have h3 : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hK2 : 0 ≤ heatK (2 * τ) y := heatK_nonneg (by positivity) y
  calc |y ^ 4 / (16 * τ ^ 4) - 3 * y ^ 2 / (4 * τ ^ 3) + 3 / (4 * τ ^ 2)| *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y)
      ≤ ((s ^ 2 + 3 * s + 1) / τ ^ 2) *
        (Real.sqrt 2 * Real.exp (-(s / 2)) * heatK (2 * τ) y) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (Real.sqrt 2 / τ ^ 2) * ((s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2))) *
        heatK (2 * τ) y := by ring
    _ ≤ (2 / τ ^ 2) * 23 * heatK (2 * τ) y := by
        refine mul_le_mul_of_nonneg_right ?_ hK2
        exact mul_le_mul (div_le_div_of_nonneg_right hs2 (sq_nonneg τ)) hexp_bd
          (by positivity) (by positivity)
    _ = (46 / τ ^ 2) * heatK (2 * τ) y := by ring

lemma integrable_abs_heatKyyyy {τ : ℝ} (hτ : 0 < τ) : Integrable (fun y => |heatKyyyy τ y|) :=
  ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul (46 / τ ^ 2)).mono'
    (heatKyyyy_continuous τ).abs.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]; exact heatKyyyy_abs_le_heatK2 hτ y)

lemma integral_abs_heatKyyyy_le {τ : ℝ} (hτ : 0 < τ) : ∫ y : ℝ, |heatKyyyy τ y| ≤ 46 / τ ^ 2 := by
  calc ∫ y : ℝ, |heatKyyyy τ y|
      ≤ ∫ y : ℝ, (46 / τ ^ 2) * heatK (2 * τ) y :=
        integral_mono (integrable_abs_heatKyyyy hτ)
          ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul _)
          (heatKyyyy_abs_le_heatK2 hτ)
    _ = (46 / τ ^ 2) * ∫ y : ℝ, heatK (2 * τ) y := integral_const_mul _ _
    _ = 46 / τ ^ 2 := by rw [integral_heatK (by positivity), mul_one]

lemma integrable_symDiff2K {τ : ℝ} (hτ : 0 < τ) (h : ℝ) : Integrable (symDiff2K τ h) := by
  have heq : symDiff2K τ h =
      fun y => (heatK τ (y + h) + heatK τ (y - h) - 2 * heatK τ y) / h ^ 2 := by
    ext y; exact symDiff2K_eq_even τ h y
  rw [heq]
  exact ((((integrable_heatK hτ).comp_add_right h).add
    ((integrable_heatK hτ).comp_sub_right h)).sub
    ((integrable_heatK hτ).const_mul 2)).div_const (h ^ 2)

lemma integral_symDiff2K_eq_zero {τ : ℝ} (hτ : 0 < τ) (h : ℝ) :
    ∫ y : ℝ, symDiff2K τ h y = 0 := by
  have heq : symDiff2K τ h =
      fun y => (heatK τ (y + h) + heatK τ (y - h) - 2 * heatK τ y) / h ^ 2 := by
    ext y; exact symDiff2K_eq_even τ h y
  have hsum : Integrable (fun y : ℝ => heatK τ (y + h) + heatK τ (y - h)) :=
    ((integrable_heatK hτ).comp_add_right h).add ((integrable_heatK hτ).comp_sub_right h)
  rw [heq, integral_div, integral_sub hsum ((integrable_heatK hτ).const_mul 2),
      integral_add ((integrable_heatK hτ).comp_add_right h)
        ((integrable_heatK hτ).comp_sub_right h),
      integral_const_mul, integral_add_right_eq_self (heatK τ) h,
      integral_sub_right_eq_self (heatK τ) h, integral_heatK hτ]
  ring

lemma integral_abs_symDiff2K_le_four_div_sq {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) :
    ∫ y : ℝ, |symDiff2K τ h y| ≤ 4 / h ^ 2 := by
  have hpw : ∀ y : ℝ, |symDiff2K τ h y| ≤
      (heatK τ (y + h) + heatK τ (y - h) + 2 * heatK τ y) / h ^ 2 := by
    intro y
    rw [symDiff2K_eq_even, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
    calc |heatK τ (y + h) + heatK τ (y - h) - 2 * heatK τ y|
        ≤ |heatK τ (y + h) + heatK τ (y - h)| + |2 * heatK τ y| := abs_sub _ _
      _ ≤ (|heatK τ (y + h)| + |heatK τ (y - h)|) + |2 * heatK τ y| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = heatK τ (y + h) + heatK τ (y - h) + 2 * heatK τ y := by
          rw [abs_of_pos (heatK_pos hτ _), abs_of_pos (heatK_pos hτ _),
              abs_of_pos (mul_pos (by norm_num) (heatK_pos hτ _))]
  have hsum : Integrable (fun y : ℝ => heatK τ (y + h) + heatK τ (y - h)) :=
    ((integrable_heatK hτ).comp_add_right h).add ((integrable_heatK hτ).comp_sub_right h)
  have hrhs : Integrable (fun y => (heatK τ (y + h) + heatK τ (y - h) + 2 * heatK τ y) / h ^ 2) :=
    (hsum.add ((integrable_heatK hτ).const_mul 2)).div_const (h ^ 2)
  calc ∫ y : ℝ, |symDiff2K τ h y|
      ≤ ∫ y : ℝ, (heatK τ (y + h) + heatK τ (y - h) + 2 * heatK τ y) / h ^ 2 :=
        integral_mono (integrable_symDiff2K hτ h).abs hrhs hpw
    _ = ((∫ y : ℝ, heatK τ (y + h)) + (∫ y : ℝ, heatK τ (y - h)) +
          2 * (∫ y : ℝ, heatK τ y)) / h ^ 2 := by
        rw [integral_div, integral_add hsum ((integrable_heatK hτ).const_mul 2),
            integral_add ((integrable_heatK hτ).comp_add_right h)
              ((integrable_heatK hτ).comp_sub_right h),
            integral_const_mul]
    _ = 4 / h ^ 2 := by
        rw [integral_add_right_eq_self (heatK τ) h, integral_sub_right_eq_self (heatK τ) h,
            integral_heatK hτ]; ring

lemma symDiff2K_eq_integral_heatKyy {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) (y : ℝ) :
    symDiff2K τ h y = (h ^ 2)⁻¹ * ∫ s in (0 : ℝ)..h, (h - s) *
      (heatKyy τ (y + s) + heatKyy τ (y - s)) := by
  let P : ℝ → ℝ := fun s =>
    (h - s) * (heatKy τ (y + s) - heatKy τ (y - s)) + (heatK τ (y + s) + heatK τ (y - s))
  have hP_deriv : ∀ s : ℝ, HasDerivAt P ((h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s))) s := by
    intro s
    have hadd : HasDerivAt (fun t : ℝ => y + t) 1 s := by
      have := (hasDerivAt_const s y).add (hasDerivAt_id s); rwa [zero_add] at this
    have hsub : HasDerivAt (fun t : ℝ => y - t) (-1) s := by
      have := (hasDerivAt_const s y).sub (hasDerivAt_id s); rwa [zero_sub] at this
    have hhs : HasDerivAt (fun t : ℝ => h - t) (-1) s := by
      have := (hasDerivAt_const s h).sub (hasDerivAt_id s); rwa [zero_sub] at this
    have hK1 : HasDerivAt (fun t => heatK τ (y + t)) (heatKy τ (y + s)) s := by
      have := (hasDerivAt_heatK_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hK2 : HasDerivAt (fun t => heatK τ (y - t)) (-heatKy τ (y - s)) s := by
      have := (hasDerivAt_heatK_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have hKy1 : HasDerivAt (fun t => heatKy τ (y + t)) (heatKyy τ (y + s)) s := by
      have := (hasDerivAt_heatKy_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hKy2 : HasDerivAt (fun t => heatKy τ (y - t)) (-heatKyy τ (y - s)) s := by
      have := (hasDerivAt_heatKy_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have htot := (hhs.mul (hKy1.sub hKy2)).add (hK1.add hK2)
    dsimp only [Pi.sub_apply, Pi.add_apply] at htot
    have hdeq : -1 * (heatKy τ (y + s) - heatKy τ (y - s)) +
        (h - s) * (heatKyy τ (y + s) - -heatKyy τ (y - s)) +
        (heatKy τ (y + s) + -heatKy τ (y - s)) =
        (h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s)) := by ring
    rw [hdeq] at htot; exact htot
  have hcont : Continuous (fun s => (h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s))) :=
    ((continuous_const (y := h)).sub continuous_id).mul
      (((heatKyy_continuous τ).comp ((continuous_const (y := y)).add continuous_id)).add
        ((heatKyy_continuous τ).comp ((continuous_const (y := y)).sub continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP_deriv s)
    (hcont.intervalIntegrable 0 h)
  rw [hftc, symDiff2K_eq_even]
  dsimp [P]
  simp only [sub_self, zero_mul, zero_add, add_zero, sub_zero, mul_zero]
  field_simp [ne_of_gt hh]
  ring

lemma integral_abs_symDiff2K_le_six_div_tau {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) :
    ∫ y : ℝ, |symDiff2K τ h y| ≤ 6 / τ := by
  let f : ℝ × ℝ → ℝ := fun p => (h - p.1) * (|heatKyy τ (p.2 + p.1)| + |heatKyy τ (p.2 - p.1)|)
  have hf_cont : Continuous f :=
    ((continuous_const (y := h)).sub continuous_fst).mul
      ((((heatKyy_continuous τ).comp (continuous_snd.add continuous_fst)).abs).add
        (((heatKyy_continuous τ).comp (continuous_snd.sub continuous_fst)).abs))
  have hf_slice_int : ∀ s : ℝ, Integrable (fun y => f (s, y)) volume := fun s =>
    (((integrable_abs_heatKyy hτ).comp_add_right s).add
      ((integrable_abs_heatKyy hτ).comp_sub_right s)).const_mul (h - s)
  have hf_slice_val : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ∫ y : ℝ, ‖f (s, y)‖ = (h - s) * (2 * ∫ y : ℝ, |heatKyy τ y|) := by
    intro s hs
    have hnn : 0 ≤ h - s := sub_nonneg.mpr hs.2
    have heq : (fun y => ‖f (s, y)‖) = fun y => f (s, y) := by
      ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
    rw [heq]; dsimp [f]
    rw [integral_const_mul,
        integral_add ((integrable_abs_heatKyy hτ).comp_add_right s)
          ((integrable_abs_heatKyy hτ).comp_sub_right s),
        integral_add_right_eq_self (fun z => |heatKyy τ z|) s,
        integral_sub_right_eq_self (fun z => |heatKyy τ z|) s]
    ring
  have hf_prod_int : Integrable f ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
    rw [integrable_prod_iff hf_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hf_slice_int, ?_⟩
    have hlin_int : Integrable (fun s => (h - s) * (2 * ∫ y : ℝ, |heatKyy τ y|))
        (volume.restrict (Set.Ioc 0 h)) :=
      (((continuous_const (y := h)).sub continuous_id).mul continuous_const).integrableOn_Ioc
    refine hlin_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hf_slice_val s hs).symm
  have hpw : ∀ y : ℝ, |symDiff2K τ h y| ≤ (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) := by
    intro y
    rw [symDiff2K_eq_integral_heatKyy hτ hh y, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hh))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_of_le (le_of_lt hh)]
    calc |∫ s in (0 : ℝ)..h, (h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s))|
        ≤ ∫ s in (0 : ℝ)..h, |(h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s))| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hh)
      _ ≤ ∫ s in (0 : ℝ)..h, f (s, y) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hh) ?_ ?_ (fun s hs => ?_)
          · exact ((((continuous_const (y := h)).sub continuous_id).mul
              (((heatKyy_continuous τ).comp ((continuous_const (y := y)).add continuous_id)).add
                ((heatKyy_continuous τ).comp ((continuous_const (y := y)).sub continuous_id)))).abs
              ).intervalIntegrable 0 h
          · exact (hf_cont.comp
              (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 h
          · dsimp [f]
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sub_nonneg.mpr hs.2)
  have hrhs_int : Integrable (fun y => (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y)) volume :=
    hf_prod_int.integral_prod_right.const_mul (h ^ 2)⁻¹
  have hs_int_eq : ∫ s in (0 : ℝ)..h, (h - s) = h ^ 2 / 2 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => -((h - t) ^ 2 / 2)) (h - s) s := by
      intro s
      have hhs : HasDerivAt (fun t : ℝ => h - t) (-1) s := by
        have := (hasDerivAt_const s h).sub (hasDerivAt_id s); rwa [zero_sub] at this
      have hp : HasDerivAt (fun t : ℝ => (h - t) ^ 2) (2 * (h - s) * -1) s := by
        have h2 := (hasDerivAt_pow 2 (h - s)).comp s hhs
        rwa [Nat.cast_ofNat, pow_one] at h2
      have hn := (hp.div_const 2).neg
      have hdeq : -(2 * (h - s) * -1 / 2) = h - s := by ring
      rw [hdeq] at hn; exact hn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((continuous_const (y := h)).sub continuous_id).intervalIntegrable 0 h)]
    ring
  calc ∫ y : ℝ, |symDiff2K τ h y|
      ≤ ∫ y : ℝ, (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) :=
        integral_mono (integrable_symDiff2K hτ h).abs hrhs_int hpw
    _ = (h ^ 2)⁻¹ * ∫ y : ℝ, ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) := integral_const_mul _ _
    _ = (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, ∫ y : ℝ, f (s, y) := by
        rw [← integral_integral_swap hf_prod_int]
    _ = (h ^ 2)⁻¹ * ∫ s in (0 : ℝ)..h, (h - s) * (2 * ∫ y : ℝ, |heatKyy τ y|) := by
        congr 1
        rw [intervalIntegral.integral_of_le (le_of_lt hh)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hnn : 0 ≤ h - s := sub_nonneg.mpr hs.2
        have h1 := hf_slice_val s hs
        have h2 : (fun y => ‖f (s, y)‖) = fun y => f (s, y) := by
          ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
        rwa [h2] at h1
    _ = (h ^ 2)⁻¹ * ((h ^ 2 / 2) * (2 * ∫ y : ℝ, |heatKyy τ y|)) := by
        rw [intervalIntegral.integral_mul_const, hs_int_eq]
    _ = ∫ y : ℝ, |heatKyy τ y| := by field_simp [ne_of_gt hh]
    _ ≤ 6 / τ := integral_abs_heatKyy_le hτ

lemma symDiff2K_sub_heatKyy_eq_integral {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) (y : ℝ) :
    symDiff2K τ h y - heatKyy τ y = (h ^ 2)⁻¹ * ∫ s in (0 : ℝ)..h, ((h - s) ^ 3 / 6) *
      (heatKyyyy τ (y + s) + heatKyyyy τ (y - s)) := by
  let Q : ℝ → ℝ := fun s =>
    (heatK τ (y + s) + heatK τ (y - s)) +
    (h - s) * (heatKy τ (y + s) - heatKy τ (y - s)) +
    ((h - s) ^ 2 / 2) * (heatKyy τ (y + s) + heatKyy τ (y - s)) +
    ((h - s) ^ 3 / 6) * (heatKyyy τ (y + s) - heatKyyy τ (y - s))
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q
      (((h - s) ^ 3 / 6) * (heatKyyyy τ (y + s) + heatKyyyy τ (y - s))) s := by
    intro s
    have hadd : HasDerivAt (fun t : ℝ => y + t) 1 s := by
      have := (hasDerivAt_const s y).add (hasDerivAt_id s); rwa [zero_add] at this
    have hsub : HasDerivAt (fun t : ℝ => y - t) (-1) s := by
      have := (hasDerivAt_const s y).sub (hasDerivAt_id s); rwa [zero_sub] at this
    have hhs : HasDerivAt (fun t : ℝ => h - t) (-1) s := by
      have := (hasDerivAt_const s h).sub (hasDerivAt_id s); rwa [zero_sub] at this
    have hhs2 : HasDerivAt (fun t : ℝ => (h - t) ^ 2 / 2) (-(h - s)) s := by
      have hp := (hasDerivAt_pow 2 (h - s)).comp s hhs
      have hd := hp.div_const 2
      have hdeq : (2 : ℕ) * (h - s) ^ (2 - 1) * -1 / 2 = -(h - s) := by norm_num; ring
      rw [hdeq] at hd; exact hd
    have hhs3 : HasDerivAt (fun t : ℝ => (h - t) ^ 3 / 6) (-((h - s) ^ 2 / 2)) s := by
      have hp := (hasDerivAt_pow 3 (h - s)).comp s hhs
      have hd := hp.div_const 6
      have hdeq : (3 : ℕ) * (h - s) ^ (3 - 1) * -1 / 6 = -((h - s) ^ 2 / 2) := by norm_num; ring
      rw [hdeq] at hd; exact hd
    have hK1 : HasDerivAt (fun t => heatK τ (y + t)) (heatKy τ (y + s)) s := by
      have := (hasDerivAt_heatK_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hK2 : HasDerivAt (fun t => heatK τ (y - t)) (-heatKy τ (y - s)) s := by
      have := (hasDerivAt_heatK_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have hKy1 : HasDerivAt (fun t => heatKy τ (y + t)) (heatKyy τ (y + s)) s := by
      have := (hasDerivAt_heatKy_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hKy2 : HasDerivAt (fun t => heatKy τ (y - t)) (-heatKyy τ (y - s)) s := by
      have := (hasDerivAt_heatKy_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have hKyy1 : HasDerivAt (fun t => heatKyy τ (y + t)) (heatKyyy τ (y + s)) s := by
      have := (hasDerivAt_heatKyy_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hKyy2 : HasDerivAt (fun t => heatKyy τ (y - t)) (-heatKyyy τ (y - s)) s := by
      have := (hasDerivAt_heatKyy_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have hKyyy1 : HasDerivAt (fun t => heatKyyy τ (y + t)) (heatKyyyy τ (y + s)) s := by
      have := (hasDerivAt_heatKyyy_y hτ (y + s)).comp s hadd; rwa [mul_one] at this
    have hKyyy2 : HasDerivAt (fun t => heatKyyy τ (y - t)) (-heatKyyyy τ (y - s)) s := by
      have := (hasDerivAt_heatKyyy_y hτ (y - s)).comp s hsub; rwa [mul_neg_one] at this
    have htot := (((hK1.add hK2).add (hhs.mul (hKy1.sub hKy2))).add
      (hhs2.mul (hKyy1.add hKyy2))).add (hhs3.mul (hKyyy1.sub hKyyy2))
    dsimp only [Pi.sub_apply, Pi.add_apply] at htot
    have hdeq : heatKy τ (y + s) + -heatKy τ (y - s) +
        (-1 * (heatKy τ (y + s) - heatKy τ (y - s)) +
          (h - s) * (heatKyy τ (y + s) - -heatKyy τ (y - s))) +
        (-(h - s) * (heatKyy τ (y + s) + heatKyy τ (y - s)) +
          (h - s) ^ 2 / 2 * (heatKyyy τ (y + s) + -heatKyyy τ (y - s))) +
        (-((h - s) ^ 2 / 2) * (heatKyyy τ (y + s) - heatKyyy τ (y - s)) +
          (h - s) ^ 3 / 6 * (heatKyyyy τ (y + s) - -heatKyyyy τ (y - s))) =
        (h - s) ^ 3 / 6 * (heatKyyyy τ (y + s) + heatKyyyy τ (y - s)) := by ring
    rw [hdeq] at htot; exact htot
  have hcont : Continuous (fun s => ((h - s) ^ 3 / 6) *
      (heatKyyyy τ (y + s) + heatKyyyy τ (y - s))) :=
    ((((continuous_const (y := h)).sub continuous_id).pow 3).div_const 6).mul
      (((heatKyyyy_continuous τ).comp ((continuous_const (y := y)).add continuous_id)).add
        ((heatKyyyy_continuous τ).comp ((continuous_const (y := y)).sub continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hQ_deriv s)
    (hcont.intervalIntegrable 0 h)
  rw [hftc, symDiff2K_eq_even]
  dsimp [Q]
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_pow (by norm_num : (3 : ℕ) ≠ 0),
    zero_div, zero_mul, add_zero, sub_zero, mul_zero]
  field_simp [ne_of_gt hh]
  ring

lemma integral_abs_symDiff2K_sub_heatKyy_le {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) :
    ∫ y : ℝ, |symDiff2K τ h y - heatKyy τ y| ≤ 4 * h ^ 2 / τ ^ 2 := by
  let f : ℝ × ℝ → ℝ := fun p =>
    ((h - p.1) ^ 3 / 6) * (|heatKyyyy τ (p.2 + p.1)| + |heatKyyyy τ (p.2 - p.1)|)
  have hf_cont : Continuous f :=
    ((((continuous_const (y := h)).sub continuous_fst).pow 3).div_const 6).mul
      ((((heatKyyyy_continuous τ).comp (continuous_snd.add continuous_fst)).abs).add
        (((heatKyyyy_continuous τ).comp (continuous_snd.sub continuous_fst)).abs))
  have hf_slice_int : ∀ s : ℝ, Integrable (fun y => f (s, y)) volume := fun s =>
    (((integrable_abs_heatKyyyy hτ).comp_add_right s).add
      ((integrable_abs_heatKyyyy hτ).comp_sub_right s)).const_mul ((h - s) ^ 3 / 6)
  have hf_slice_val : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ∫ y : ℝ, ‖f (s, y)‖ = ((h - s) ^ 3 / 6) * (2 * ∫ y : ℝ, |heatKyyyy τ y|) := by
    intro s hs
    have hnn : 0 ≤ (h - s) ^ 3 / 6 := div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) 3) (by norm_num)
    have heq : (fun y => ‖f (s, y)‖) = fun y => f (s, y) := by
      ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
    rw [heq]; dsimp [f]
    rw [integral_const_mul,
        integral_add ((integrable_abs_heatKyyyy hτ).comp_add_right s)
          ((integrable_abs_heatKyyyy hτ).comp_sub_right s),
        integral_add_right_eq_self (fun z => |heatKyyyy τ z|) s,
        integral_sub_right_eq_self (fun z => |heatKyyyy τ z|) s]
    ring
  have hf_prod_int : Integrable f ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
    rw [integrable_prod_iff hf_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hf_slice_int, ?_⟩
    have hlin_int : Integrable (fun s => ((h - s) ^ 3 / 6) * (2 * ∫ y : ℝ, |heatKyyyy τ y|))
        (volume.restrict (Set.Ioc 0 h)) :=
      (((((continuous_const (y := h)).sub continuous_id).pow 3).div_const 6).mul
        continuous_const).integrableOn_Ioc
    refine hlin_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hf_slice_val s hs).symm
  have hpw : ∀ y : ℝ, |symDiff2K τ h y - heatKyy τ y| ≤
      (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) := by
    intro y
    rw [symDiff2K_sub_heatKyy_eq_integral hτ hh y, abs_mul,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hh))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_of_le (le_of_lt hh)]
    calc |∫ s in (0 : ℝ)..h, ((h - s) ^ 3 / 6) * (heatKyyyy τ (y + s) + heatKyyyy τ (y - s))|
        ≤ ∫ s in (0 : ℝ)..h,
            |((h - s) ^ 3 / 6) * (heatKyyyy τ (y + s) + heatKyyyy τ (y - s))| :=
          intervalIntegral.abs_integral_le_integral_abs (le_of_lt hh)
      _ ≤ ∫ s in (0 : ℝ)..h, f (s, y) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hh) ?_ ?_ (fun s hs => ?_)
          · exact ((((((continuous_const (y := h)).sub continuous_id).pow 3).div_const 6).mul
              (((heatKyyyy_continuous τ).comp ((continuous_const (y := y)).add continuous_id)).add
                ((heatKyyyy_continuous τ).comp
                  ((continuous_const (y := y)).sub continuous_id)))).abs
              ).intervalIntegrable 0 h
          · exact (hf_cont.comp
              (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 h
          · dsimp [f]
            have hnn : 0 ≤ (h - s) ^ 3 / 6 :=
              div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) 3) (by norm_num)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hnn
  have hrhs_int : Integrable (fun y => (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y)) volume :=
    hf_prod_int.integral_prod_right.const_mul (h ^ 2)⁻¹
  have hlhs_int : Integrable (fun y => |symDiff2K τ h y - heatKyy τ y|) volume :=
    ((integrable_symDiff2K hτ h).sub (integrable_abs_heatKyy hτ |> fun hi =>
      hi.mono' (heatKyy_continuous τ).aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]))).abs
  have hs_int_eq : ∫ s in (0 : ℝ)..h, ((h - s) ^ 3 / 6) = h ^ 4 / 24 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => -((h - t) ^ 4 / 24)) ((h - s) ^ 3 / 6) s := by
      intro s
      have hhs : HasDerivAt (fun t : ℝ => h - t) (-1) s := by
        have := (hasDerivAt_const s h).sub (hasDerivAt_id s); rwa [zero_sub] at this
      have hp := (hasDerivAt_pow 4 (h - s)).comp s hhs
      have hn := (hp.div_const 24).neg
      have hdeq : -((4 : ℕ) * (h - s) ^ (4 - 1) * -1 / 24) = (h - s) ^ 3 / 6 := by norm_num; ring
      rw [hdeq] at hn; exact hn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (((((continuous_const (y := h)).sub continuous_id).pow 3).div_const
        6).intervalIntegrable 0 h)]
    ring
  calc ∫ y : ℝ, |symDiff2K τ h y - heatKyy τ y|
      ≤ ∫ y : ℝ, (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) :=
        integral_mono hlhs_int hrhs_int hpw
    _ = (h ^ 2)⁻¹ * ∫ y : ℝ, ∫ s in Set.Ioc (0 : ℝ) h, f (s, y) := integral_const_mul _ _
    _ = (h ^ 2)⁻¹ * ∫ s in Set.Ioc (0 : ℝ) h, ∫ y : ℝ, f (s, y) := by
        rw [← integral_integral_swap hf_prod_int]
    _ = (h ^ 2)⁻¹ * ∫ s in (0 : ℝ)..h, ((h - s) ^ 3 / 6) * (2 * ∫ y : ℝ, |heatKyyyy τ y|) := by
        congr 1
        rw [intervalIntegral.integral_of_le (le_of_lt hh)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hnn : 0 ≤ (h - s) ^ 3 / 6 :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) 3) (by norm_num)
        have h1 := hf_slice_val s hs
        have h2 : (fun y => ‖f (s, y)‖) = fun y => f (s, y) := by
          ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
        rwa [h2] at h1
    _ = (h ^ 2)⁻¹ * ((h ^ 4 / 24) * (2 * ∫ y : ℝ, |heatKyyyy τ y|)) := by
        rw [intervalIntegral.integral_mul_const, hs_int_eq]
    _ = (h ^ 2 / 12) * ∫ y : ℝ, |heatKyyyy τ y| := by field_simp [ne_of_gt hh]; ring
    _ ≤ (h ^ 2 / 12) * (46 / τ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_abs_heatKyyyy_le hτ) (by positivity)
    _ ≤ 4 * h ^ 2 / τ ^ 2 := by
        have hnn : 0 ≤ h ^ 2 / τ ^ 2 := by positivity
        have heq : (h ^ 2 / 12) * (46 / τ ^ 2) = (46 / 12 : ℝ) * (h ^ 2 / τ ^ 2) := by ring
        have heq2 : 4 * h ^ 2 / τ ^ 2 = 4 * (h ^ 2 / τ ^ 2) := by ring
        rw [heq, heq2]; linarith

lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ τ in a..b, (1 / τ ^ 2 : ℝ) = 1 / a - 1 / b := by
  have hd : ∀ τ ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -(1 / s)) (1 / τ ^ 2) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hab] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le ha hτ.1
    have hdiv := (hasDerivAt_const τ (1 : ℝ)).div (hasDerivAt_id τ) (ne_of_gt hτ0)
    have hneg := hdiv.neg
    dsimp only [id_eq] at hneg
    have hdeq : -((0 * τ - 1 * 1) / τ ^ 2) = 1 / τ ^ 2 := by ring
    rw [hdeq] at hneg; exact hneg
  have hcont : ContinuousOn (fun τ : ℝ => (1 / τ ^ 2 : ℝ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuous_pow 2).continuousOn
      (fun τ hτ => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha hτ.1)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  ring

lemma integral_log_singular {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ τ in a..b, (1 / (τ * (1 - Real.log τ))) =
      Real.log (1 - Real.log a) - Real.log (1 - Real.log b) := by
  have hd : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => -Real.log (1 - Real.log s)) (1 / (τ * (1 - Real.log τ))) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hab] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le ha hτ.1
    have hτ1 : τ ≤ 1 := le_trans hτ.2 hb
    have hden : 1 - Real.log τ ≠ 0 := by have := one_sub_log_pos hτ0 hτ1; linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 - Real.log s) (-τ⁻¹) τ := by
      have := (hasDerivAt_const τ (1 : ℝ)).sub (Real.hasDerivAt_log (ne_of_gt hτ0))
      rwa [zero_sub] at this
    have h2 := (h1.log hden).neg
    have hdeq : -(-τ⁻¹ / (1 - Real.log τ)) = 1 / (τ * (1 - Real.log τ)) := by
      field_simp [ne_of_gt hτ0, hden]
    rw [hdeq] at h2; exact h2
  have hcont : ContinuousOn (fun τ : ℝ => 1 / (τ * (1 - Real.log τ))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_id.mul ?_) ?_
    · refine continuousOn_const.sub (Real.continuousOn_log.mono ?_)
      intro τ hτ; exact ne_of_gt (lt_of_lt_of_le ha hτ.1)
    · intro τ hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le ha hτ.1
      have hτ1 : τ ≤ 1 := le_trans hτ.2 hb
      have hden : 0 < 1 - Real.log τ := by have := one_sub_log_pos hτ0 hτ1; linarith
      exact ne_of_gt (mul_pos hτ0 hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  ring

/-- Duhamel formula for the symmetric second difference `Δ_h² u(0, t₀)`. -/
lemma duhamel_symDiff2 {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u)
    {t₀ : ℝ} (h : ℝ) (ht₀ : t₀ ∈ Set.Ioc 0 T) (m : ℕ) :
    symDiff2 (fun x => u x t₀) h =
      (∫ y : ℝ, symDiff2K t₀ h y * u0Fun y) +
      ∫ τ in (0 : ℝ)..t₀,
        ∫ y : ℝ, symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m)) := by
  have ⟨_, hu_cont, _⟩ := hsol
  have hd_h := duhamel_formula hsol h ht₀
  have hd_nh := duhamel_formula hsol (-h) ht₀
  have hd_0 := duhamel_formula hsol 0 ht₀
  have hint_u0 : ∀ x : ℝ, Integrable (fun y : ℝ => heatK t₀ (x - y) * u0Fun y) := by
    intro x
    refine ((integrable_heatK ht₀.1).comp_sub_left x).mono'
      ((((heatK_continuous t₀).comp ((continuous_const (y := x)).sub continuous_id)).mul
        u0Fun_continuous).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos ht₀.1 _)]
    exact mul_le_of_le_one_right (heatK_nonneg ht₀.1 _) (u0Fun_abs_le_one y)
  have hinit : ((∫ y : ℝ, heatK t₀ (h - y) * u0Fun y) +
      (∫ y : ℝ, heatK t₀ (-h - y) * u0Fun y) -
      2 * (∫ y : ℝ, heatK t₀ (0 - y) * u0Fun y)) / h ^ 2 =
      ∫ y : ℝ, symDiff2K t₀ h y * u0Fun y := by
    have hsum : Integrable (fun y : ℝ => heatK t₀ (h - y) * u0Fun y +
        heatK t₀ (-h - y) * u0Fun y) := (hint_u0 h).add (hint_u0 (-h))
    rw [← integral_add (hint_u0 h) (hint_u0 (-h)),
        ← integral_const_mul 2, ← integral_sub hsum ((hint_u0 0).const_mul 2), ← integral_div]
    congr 1; ext y; unfold symDiff2K; rw [zero_sub]; ring
  have hG_h := duhamel_G_int hu_cont h ht₀
  have hG_nh := duhamel_G_int hu_cont (-h) ht₀
  have hG_0 := duhamel_G_int hu_cont 0 ht₀
  have hnl : ((∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (h - y) * fFun (u y s)) +
      (∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (-h - y) * fFun (u y s)) -
      2 * (∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (0 - y) * fFun (u y s))) / h ^ 2 =
      ∫ τ in (0 : ℝ)..t₀,
        ∫ y : ℝ, symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m)) := by
    rw [← intervalIntegral.integral_add hG_h hG_nh,
        ← intervalIntegral.integral_const_mul 2,
        ← intervalIntegral.integral_sub (hG_h.add hG_nh) (hG_0.const_mul 2),
        ← intervalIntegral.integral_div]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun τ : ℝ => ((∫ y : ℝ, heatK τ (h - y) * fFun (u y (t₀ - τ))) +
        (∫ y : ℝ, heatK τ (-h - y) * fFun (u y (t₀ - τ))) -
        2 * (∫ y : ℝ, heatK τ (0 - y) * fFun (u y (t₀ - τ)))) / h ^ 2)
      (a := (0 : ℝ)) (b := t₀) t₀
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le (le_of_lt ht₀.1)] at hτ
    by_cases hτ0 : τ = 0
    · subst hτ0; simp [symDiff2K, heatK]
    · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
      have hts_mem : t₀ - τ ∈ Set.Icc 0 T := ⟨by linarith [hτ.2], by linarith [ht₀.2]⟩
      have huc : Continuous (fun y : ℝ => u y (t₀ - τ)) :=
        hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := t₀ - τ)))
          (fun y => ⟨trivial, hts_mem⟩)
      have hint_x : ∀ x : ℝ, Integrable (fun y : ℝ => heatK τ (x - y) * fFun (u y (t₀ - τ))) := by
        intro x
        refine (((integrable_heatK hτpos).comp_sub_left x).mul_const (2 : ℝ)).mono'
          ((((heatK_continuous τ).comp ((continuous_const (y := x)).sub continuous_id)).mul
            (fFun_continuous.comp huc)).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτpos _),
            abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds _).1)]
        exact mul_le_mul_of_nonneg_left (fFun_bounds _).2 (heatK_nonneg hτpos _)
      have hcomb : ((∫ y : ℝ, heatK τ (h - y) * fFun (u y (t₀ - τ))) +
          (∫ y : ℝ, heatK τ (-h - y) * fFun (u y (t₀ - τ))) -
          2 * (∫ y : ℝ, heatK τ (0 - y) * fFun (u y (t₀ - τ)))) / h ^ 2 =
          ∫ y : ℝ, symDiff2K τ h y * fFun (u y (t₀ - τ)) := by
        have hsum : Integrable (fun y : ℝ => heatK τ (h - y) * fFun (u y (t₀ - τ)) +
            heatK τ (-h - y) * fFun (u y (t₀ - τ))) := (hint_x h).add (hint_x (-h))
        rw [← integral_add (hint_x h) (hint_x (-h)),
            ← integral_const_mul 2,
            ← integral_sub hsum ((hint_x 0).const_mul 2),
            ← integral_div]
        congr 1; ext y; unfold symDiff2K; rw [zero_sub]; ring
      have hzero_c : ∫ y : ℝ, symDiff2K τ h y * fFun (qSeq m) = 0 := by
        rw [integral_mul_const, integral_symDiff2K_eq_zero hτpos h, zero_mul]
      have hint_sf : Integrable (fun y : ℝ => symDiff2K τ h y * fFun (u y (t₀ - τ))) := by
        refine (((integrable_symDiff2K hτpos h).abs).mul_const (2 : ℝ)).mono'
          ((((((heatK_continuous τ).comp ((continuous_const (y := h)).sub continuous_id)).add
            ((heatK_continuous τ).comp ((continuous_const (y := -h)).sub continuous_id))).sub
            (continuous_const.mul
              ((heatK_continuous τ).comp continuous_neg))).div_const (h ^ 2)).mul
            (fFun_continuous.comp huc)).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds _).1)]
        exact mul_le_mul_of_nonneg_left (fFun_bounds _).2 (abs_nonneg _)
      rw [hcomb, ← sub_zero (∫ y : ℝ, symDiff2K τ h y * fFun (u y (t₀ - τ))), ← hzero_c,
          ← integral_sub hint_sf ((integrable_symDiff2K hτpos h).mul_const (fFun (qSeq m)))]
      congr 1; ext y; ring
  unfold symDiff2
  dsimp only
  rw [hd_h, hd_nh, hd_0]
  have halg : (((∫ y : ℝ, heatK t₀ (h - y) * u0Fun y) +
      ∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (h - y) * fFun (u y s)) +
      ((∫ y : ℝ, heatK t₀ (-h - y) * u0Fun y) +
      ∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (-h - y) * fFun (u y s)) -
      2 * ((∫ y : ℝ, heatK t₀ (0 - y) * u0Fun y) +
      ∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (0 - y) * fFun (u y s))) / h ^ 2 =
      ((∫ y : ℝ, heatK t₀ (h - y) * u0Fun y) +
        (∫ y : ℝ, heatK t₀ (-h - y) * u0Fun y) -
        2 * (∫ y : ℝ, heatK t₀ (0 - y) * u0Fun y)) / h ^ 2 +
      ((∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (h - y) * fFun (u y s)) +
        (∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (-h - y) * fFun (u y s)) -
        2 * (∫ s in (0 : ℝ)..t₀, ∫ y : ℝ, heatK (t₀ - s) (0 - y) * fFun (u y s))) / h ^ 2 := by
    ring
  rw [halg, hinit, hnl]

/-- Pointwise-in-`τ` upper bound on the inner spatial integral for `τ ∈ [h², δ]`. -/
lemma singular_spatial_upper_bound {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    {m : ℕ} {t₀ d c L ρ r₀ A τ h : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hd : 5 < d) (hc : 3 < c) (hdc : 1 ≤ d - c)
    (hL : 0 < L) (hr₀ : 0 < r₀) (hA2 : 2 ≤ A)
    (hA_quad : d + 2 ≤ (c / 2 - 1 / 100) * A ^ 2)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτt : τ < t₀) (hh : 0 < h)
    (hA_in : (A + 1) * Real.sqrt τ ≤ r₀)
    (htaylor : ∀ y : ℝ, |y| ≤ r₀ →
      |u y (t₀ - τ) - qSeq m - (-d * τ + (c / 2) * y ^ 2)| ≤ (1 / 100 : ℝ) * (τ + y ^ 2))
    (hclose : ∀ y : ℝ, |y| ≤ r₀ → |u y (t₀ - τ) - qSeq m| ≤ ρ)
    (hlip : ∀ s : ℝ, |s - qSeq m| ≤ ρ →
      |fFun s - fFun (qSeq m) - wSeq m * theta (s - qSeq m)| ≤ L * |s - qSeq m|) :
    ∫ y : ℝ, symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m)) ≤
      4 * h ^ 2 / τ ^ 2 + (144 / r₀ ^ 2 + 150 * L * (d + c + 2)) -
      (wSeq m * Real.exp (-((A + 1) ^ 2 / 4)) / 8) / (τ * (1 - Real.log τ)) := by
  let φ : ℝ → ℝ := fun y => fFun (u y (t₀ - τ)) - fFun (qSeq m)
  have hts_mem : t₀ - τ ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ht₀.2]⟩
  have huc : Continuous (fun y => u y (t₀ - τ)) :=
    hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := t₀ - τ)))
      (fun y => ⟨trivial, hts_mem⟩)
  have hφ_cont : Continuous φ := (fFun_continuous.comp huc).sub continuous_const
  have hφ_bd : ∀ y, |φ y| ≤ 1 := by
    intro y; dsimp [φ]
    obtain ⟨h1, h2⟩ := fFun_bounds (u y (t₀ - τ))
    obtain ⟨h3, h4⟩ := fFun_bounds (qSeq m)
    rw [abs_le]; constructor <;> linarith
  have hint_Kyy : Integrable (heatKyy τ) :=
    (integrable_abs_heatKyy hτ0).mono' (heatKyy_continuous τ).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs])
  have hint1 : Integrable (fun y => (symDiff2K τ h y - heatKyy τ y) * φ y) := by
    refine ((integrable_symDiff2K hτ0 h).sub hint_Kyy).abs.mono' ?_ ?_
    · have hc_sd : Continuous (symDiff2K τ h) := by
        unfold symDiff2K
        exact ((((heatK_continuous τ).comp ((continuous_const (y := h)).sub continuous_id)).add
          ((heatK_continuous τ).comp ((continuous_const (y := -h)).sub continuous_id))).sub
          (continuous_const.mul ((heatK_continuous τ).comp continuous_neg))).div_const (h ^ 2)
      exact ((hc_sd.sub (heatKyy_continuous τ)).mul hφ_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)
  have hint2 : Integrable (fun y => heatKyy τ y * φ y) :=
    (integrable_abs_heatKyy hτ0).mono' ((heatKyy_continuous τ).mul hφ_cont).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y))
  have hsplit : (fun y => symDiff2K τ h y * φ y) =
      fun y => (symDiff2K τ h y - heatKyy τ y) * φ y + heatKyy τ y * φ y := by
    ext y; ring
  rw [show (fun y => symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m))) =
      fun y => symDiff2K τ h y * φ y from rfl, hsplit, integral_add hint1 hint2]
  -- Bound Part 1: Taylor error in kernel
  have hpart1 : ∫ y : ℝ, (symDiff2K τ h y - heatKyy τ y) * φ y ≤ 4 * h ^ 2 / τ ^ 2 := by
    calc ∫ y : ℝ, (symDiff2K τ h y - heatKyy τ y) * φ y
        ≤ ∫ y : ℝ, |symDiff2K τ h y - heatKyy τ y| := by
          refine integral_mono hint1 ((integrable_symDiff2K hτ0 h).sub hint_Kyy).abs fun y => ?_
          calc (symDiff2K τ h y - heatKyy τ y) * φ y
              ≤ |(symDiff2K τ h y - heatKyy τ y) * φ y| := le_abs_self _
            _ = |symDiff2K τ h y - heatKyy τ y| * |φ y| := abs_mul _ _
            _ ≤ |symDiff2K τ h y - heatKyy τ y| :=
                mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)
      _ ≤ 4 * h ^ 2 / τ ^ 2 := integral_abs_symDiff2K_sub_heatKyy_le hτ0 hh
  -- Bound Part 2: single pointwise upper bound over all y ∈ ℝ
  set cA := wSeq m * Real.exp (-((A + 1) ^ 2 / 4)) / 8
  set C0 := 144 / r₀ ^ 2 + 150 * L * (d + c + 2)
  set Iset := Set.Icc (A * Real.sqrt τ) ((A + 1) * Real.sqrt τ)
  set valI := cA / (τ * Real.sqrt τ * (1 - Real.log τ))
  have hcA_pos : 0 < cA := by
    dsimp [cA]; exact div_pos (mul_pos (wSeq_pos m) (Real.exp_pos _)) (by norm_num)
  have hden_pos : 0 < 1 - Real.log τ := by have := one_sub_log_pos hτ0 hτ1; linarith
  have hvalI_pos : 0 < valI := div_pos hcA_pos (by positivity)
  have hpw2 : ∀ y : ℝ, heatKyy τ y * φ y ≤
      C0 * heatK (2 * τ) y - Set.indicator Iset (fun _ => valI) y := by
    intro y
    by_cases hy : |y| ≤ r₀
    · -- Inside |y| ≤ r₀: decompose φ y = R_m(y) + w_m * θ(u - q_m)
      set s := u y (t₀ - τ) - qSeq m
      set R_m := φ y - wSeq m * theta s
      have hφ_eq : φ y = R_m + wSeq m * theta s := by dsimp [R_m]; ring
      have htay := abs_le.mp (htaylor y hy)
      have hs_abs : |s| ≤ (d + c + 2) * (τ + y ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith only [htay.1, htay.2, hd, hc, hτ0, sq_nonneg y]
      have hRm_bd : |R_m| ≤ L * (d + c + 2) * (τ + y ^ 2) := by
        have hl := hlip (u y (t₀ - τ)) (hclose y hy)
        dsimp [R_m, φ, s] at hl ⊢
        calc |fFun (u y (t₀ - τ)) - fFun (qSeq m) - wSeq m * theta (u y (t₀ - τ) - qSeq m)|
            ≤ L * |u y (t₀ - τ) - qSeq m| := hl
          _ ≤ L * ((d + c + 2) * (τ + y ^ 2)) := mul_le_mul_of_nonneg_left hs_abs (le_of_lt hL)
          _ = L * (d + c + 2) * (τ + y ^ 2) := by ring
      have hRm_term : heatKyy τ y * R_m ≤ C0 * heatK (2 * τ) y := by
        calc heatKyy τ y * R_m ≤ |heatKyy τ y * R_m| := le_abs_self _
          _ = |heatKyy τ y| * |R_m| := abs_mul _ _
          _ ≤ |heatKyy τ y| * (L * (d + c + 2) * (τ + y ^ 2)) :=
              mul_le_mul_of_nonneg_left hRm_bd (abs_nonneg _)
          _ = L * (d + c + 2) * ((τ + y ^ 2) * |heatKyy τ y|) := by ring
          _ ≤ L * (d + c + 2) * (150 * heatK (2 * τ) y) :=
              mul_le_mul_of_nonneg_left (heatKyy_mul_tau_add_sq_le hτ0 y) (by positivity)
          _ = 150 * L * (d + c + 2) * heatK (2 * τ) y := by ring
          _ ≤ C0 * heatK (2 * τ) y := by
              refine mul_le_mul_of_nonneg_right ?_ (heatK_nonneg (by positivity) y)
              dsimp [C0]; linarith [show (0 : ℝ) ≤ 144 / r₀ ^ 2 by positivity]
      -- Singular term: ≤ 0 everywhere on |y| ≤ r₀, and ≤ -valI on Iset!
      have hsing_nonpos : heatKyy τ y * (wSeq m * theta s) ≤ 0 := by
        by_cases hy2 : y ^ 2 ≤ 2 * τ
        · have hs_le0 : s ≤ 0 := by
            dsimp [s]; nlinarith only [htay.2, hdc, hc, hτ0, hy2]
          rw [theta_of_nonpos hs_le0, mul_zero, mul_zero]
        · push Not at hy2
          have hKyy_pos : 0 < heatKyy τ y := by
            unfold heatKyy
            refine mul_pos ?_ (heatK_pos hτ0 y)
            have h1 : 1 / (2 * τ) < y ^ 2 / (4 * τ ^ 2) := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hy2, hτ0]
            linarith only [h1]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hKyy_pos)
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (wSeq_pos m)) (theta_bounds s).2)
      have hsing_bd : heatKyy τ y * (wSeq m * theta s) ≤
          -(Set.indicator Iset (fun _ => valI) y) := by
        by_cases hyI : y ∈ Iset
        · rw [Set.indicator_of_mem hyI]
          have hy_ge : A * Real.sqrt τ ≤ y := hyI.1
          have hy_le : y ≤ (A + 1) * Real.sqrt τ := hyI.2
          have hy_pos : 0 ≤ y := le_trans (by positivity) hy_ge
          have hy2_ge : A ^ 2 * τ ≤ y ^ 2 := by
            have hmul := mul_le_mul hy_ge hy_ge (by positivity) hy_pos
            have hsq : A * Real.sqrt τ * (A * Real.sqrt τ) = A ^ 2 * τ := by
              rw [show A * Real.sqrt τ * (A * Real.sqrt τ) = A ^ 2 * (Real.sqrt τ) ^ 2 by ring,
                  Real.sq_sqrt (le_of_lt hτ0)]
            rw [hsq, ← sq] at hmul; exact hmul
          have hy2_le : y ^ 2 ≤ (A + 1) ^ 2 * τ := by
            have hmul := mul_le_mul hy_le hy_le hy_pos (by positivity)
            have hsq : (A + 1) * Real.sqrt τ * ((A + 1) * Real.sqrt τ) = (A + 1) ^ 2 * τ := by
              rw [show (A + 1) * Real.sqrt τ * ((A + 1) * Real.sqrt τ) =
                  (A + 1) ^ 2 * (Real.sqrt τ) ^ 2 by ring, Real.sq_sqrt (le_of_lt hτ0)]
            rw [hsq, ← sq] at hmul; exact hmul
          -- s ≥ τ > 0
          have hs_ge : τ ≤ s := by
            have hlow : -d * τ + (c / 2) * y ^ 2 - (1 / 100 : ℝ) * (τ + y ^ 2) ≤ s := by
              dsimp [s]; linarith only [htay.1]
            have hq : (c / 2 - 1 / 100) * (A ^ 2 * τ) ≤ (c / 2 - 1 / 100) * y ^ 2 :=
              mul_le_mul_of_nonneg_left hy2_ge (by linarith only [hc])
            have hq2 : (d + 2) * τ ≤ (c / 2 - 1 / 100) * A ^ 2 * τ :=
              mul_le_mul_of_nonneg_right hA_quad (le_of_lt hτ0)
            linarith only [hlow, hq, hq2, hτ0]
          have htheta_le : theta s ≤ -(1 / (1 - Real.log τ)) := by
            rw [← theta_of_mem_Ioc hτ0 hτ1]
            exact theta_antitone hs_ge
          -- heatKyy τ y ≥ (exp(-((A+1)^2/4)) / 8) / (τ * √τ)
          have hKyy_ge : (Real.exp (-((A + 1) ^ 2 / 4)) / 8) / (τ * Real.sqrt τ) ≤
              heatKyy τ y := by
            unfold heatKyy heatK
            have hfac1 : 1 / (2 * τ) ≤ y ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ) := by
              have hA4 : 4 ≤ A ^ 2 := by nlinarith only [hA2]
              have h4 : 4 * τ ≤ y ^ 2 := by nlinarith only [hy2_ge, hA4, hτ0]
              have hdiv1 : 1 / τ ≤ y ^ 2 / (4 * τ ^ 2) := by
                rw [div_le_div_iff₀ hτ0 (by positivity)]; nlinarith only [h4, hτ0]
              have hhalf : 1 / (2 * τ) + 1 / (2 * τ) = 1 / τ := by
                field_simp [ne_of_gt hτ0]; ring
              linarith only [hdiv1, hhalf]
            have hpi4 : 4 * Real.pi * τ ≤ 16 * τ := by
              nlinarith only [Real.pi_lt_four, hτ0]
            have hsq_le : Real.sqrt (4 * Real.pi * τ) ≤ 4 * Real.sqrt τ := by
              calc Real.sqrt (4 * Real.pi * τ) ≤ Real.sqrt (16 * τ) := Real.sqrt_le_sqrt hpi4
                _ = Real.sqrt 16 * Real.sqrt τ := Real.sqrt_mul (by norm_num) τ
                _ = 4 * Real.sqrt τ := by
                    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hinv_ge : (4 * Real.sqrt τ)⁻¹ ≤ (Real.sqrt (4 * Real.pi * τ))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq_le
            have hexp_ge : Real.exp (-((A + 1) ^ 2 / 4)) ≤ Real.exp (-y ^ 2 / (4 * τ)) := by
              refine Real.exp_le_exp.mpr ?_
              rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith only [hy2_le]
            have hK_ge : (4 * Real.sqrt τ)⁻¹ * Real.exp (-((A + 1) ^ 2 / 4)) ≤
                (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-y ^ 2 / (4 * τ)) :=
              mul_le_mul hinv_ge hexp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
            have hprod := mul_le_mul hfac1 hK_ge (by positivity)
              (le_trans (by positivity) hfac1)
            have heq : (Real.exp (-((A + 1) ^ 2 / 4)) / 8) / (τ * Real.sqrt τ) =
                (1 / (2 * τ)) * ((4 * Real.sqrt τ)⁻¹ * Real.exp (-((A + 1) ^ 2 / 4))) := by
              field_simp [ne_of_gt hτ0, ne_of_gt (Real.sqrt_pos.mpr hτ0)]; ring
            linarith only [hprod, heq]
          have hwtheta_le : wSeq m * theta s ≤ -(wSeq m / (1 - Real.log τ)) := by
            have hmul := mul_le_mul_of_nonneg_left htheta_le (le_of_lt (wSeq_pos m))
            have heq : wSeq m * -(1 / (1 - Real.log τ)) = -(wSeq m / (1 - Real.log τ)) := by ring
            linarith only [hmul, heq]
          have hKyy_pos : 0 < heatKyy τ y := lt_of_lt_of_le (by positivity) hKyy_ge
          calc heatKyy τ y * (wSeq m * theta s)
              ≤ heatKyy τ y * -(wSeq m / (1 - Real.log τ)) :=
                mul_le_mul_of_nonneg_left hwtheta_le (le_of_lt hKyy_pos)
            _ = -(heatKyy τ y * (wSeq m / (1 - Real.log τ))) := by ring
            _ ≤ -(((Real.exp (-((A + 1) ^ 2 / 4)) / 8) / (τ * Real.sqrt τ)) *
                (wSeq m / (1 - Real.log τ))) := by
                refine neg_le_neg (mul_le_mul_of_nonneg_right hKyy_ge
                  (div_nonneg (le_of_lt (wSeq_pos m)) (le_of_lt hden_pos)))
            _ = -valI := by
                dsimp [valI, cA]
                field_simp [ne_of_gt hτ0, ne_of_gt (Real.sqrt_pos.mpr hτ0), ne_of_gt hden_pos]
        · rw [Set.indicator_of_notMem hyI, neg_zero]
          exact hsing_nonpos
      rw [hφ_eq, mul_add]
      linarith
    · -- Outside |y| ≤ r₀: y ∉ Iset and |Kyy| ≤ (144/r₀²) * K(2τ)
      push Not at hy
      have hy_not_I : y ∉ Iset := by
        intro hmem
        have : |y| ≤ (A + 1) * Real.sqrt τ := by
          rw [abs_of_nonneg (le_trans (by positivity) hmem.1)]; exact hmem.2
        linarith
      rw [Set.indicator_of_notMem hy_not_I, sub_zero]
      calc heatKyy τ y * φ y ≤ |heatKyy τ y * φ y| := le_abs_self _
        _ = |heatKyy τ y| * |φ y| := abs_mul _ _
        _ ≤ |heatKyy τ y| := mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)
        _ ≤ (144 / r₀ ^ 2) * heatK (2 * τ) y := heatKyy_tail_le hτ0 hr₀ (le_of_lt hy)
        _ ≤ C0 * heatK (2 * τ) y := by
            refine mul_le_mul_of_nonneg_right ?_ (heatK_nonneg (by positivity) y)
            dsimp [C0]; linarith [show (0 : ℝ) ≤ 150 * L * (d + c + 2) by positivity]
  have hind_int : Integrable (Set.indicator Iset (fun _ : ℝ => valI)) volume :=
    (integrableOn_const
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hpart2 : ∫ y : ℝ, heatKyy τ y * φ y ≤
      C0 - cA / (τ * (1 - Real.log τ)) := by
    calc ∫ y : ℝ, heatKyy τ y * φ y
        ≤ ∫ y : ℝ, (C0 * heatK (2 * τ) y - Set.indicator Iset (fun _ => valI) y) :=
          integral_mono hint2
            (((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul C0).sub hind_int) hpw2
      _ = (∫ y : ℝ, C0 * heatK (2 * τ) y) - ∫ y : ℝ, Set.indicator Iset (fun _ => valI) y :=
          integral_sub ((integrable_heatK (show 0 < 2 * τ by positivity)).const_mul C0) hind_int
      _ = C0 - cA / (τ * (1 - Real.log τ)) := by
          rw [integral_const_mul, integral_heatK (by positivity), mul_one,
              integral_indicator_const valI measurableSet_Icc, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by nlinarith only [Real.sqrt_nonneg τ]), smul_eq_mul]
          congr 1
          dsimp [valI]
          have hlen : (A + 1) * Real.sqrt τ - A * Real.sqrt τ = Real.sqrt τ := by ring
          rw [hlen]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hτ0), ne_of_gt hτ0, ne_of_gt hden_pos]
  linarith

/-- No bounded classical solution exists for `(u0Fun, fFun)` on any positive time interval. -/
lemma no_classical_solution {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution u0Fun fFun T u) : False := by
  have ⟨⟨_, _⟩, hu_cont, _, ut, ux, uxx, hut_cont, _, huxx_cont,
        hut, hux, huxx, hpde⟩ := hsol
  obtain ⟨m, t₀, ht₀, hu_eq, hux0, hut_gt, huxx_gt⟩ :=
    exists_rational_crossing hT hsol hu_cont hut_cont hut hux hpde
  set d := ut 0 t₀
  set c := uxx 0 t₀
  have hdc : 1 ≤ d - c := by
    have hp := hpde 0 t₀ ⟨ht₀.1, le_of_lt ht₀.2⟩
    have hf := (fFun_bounds (u 0 t₀)).1
    dsimp [d, c]; linarith
  obtain ⟨h₁, hh₁_pos, hh₁⟩ :=
    symDiff2_lower_bound (solution_even hsol) hux huxx ⟨ht₀.1, le_of_lt ht₀.2⟩ hux0
  obtain ⟨L, hL, ρ, hρ, hlip⟩ := fFun_remainder_lipschitz m
  obtain ⟨r₁, hr₁_pos, δ₁, hδ₁_pos, hδ₁_lt, htay₁⟩ :=
    solution_local_taylor hut_cont huxx_cont hut hux huxx ht₀ hux0
  -- Choose A ≥ 2 so that (c/2 - 1/100) * A² ≥ d + 2
  set A := Real.sqrt (3 * (d + 2) / c) + 2
  have hA2 : 2 ≤ A := by dsimp [A]; linarith [Real.sqrt_nonneg (3 * (d + 2) / c)]
  have hA_quad : d + 2 ≤ (c / 2 - 1 / 100) * A ^ 2 := by
    have hsq_ge : 3 * (d + 2) / c ≤ A ^ 2 := by
      have h1 : Real.sqrt (3 * (d + 2) / c) ≤ A := by dsimp [A]; linarith
      have h2 := mul_le_mul h1 h1 (Real.sqrt_nonneg _) (by linarith)
      rw [Real.mul_self_sqrt (by positivity), ← sq] at h2; exact h2
    have hc3 : c / 3 ≤ c / 2 - 1 / 100 := by linarith
    calc d + 2 = (c / 3) * (3 * (d + 2) / c) := by field_simp [ne_of_gt (by linarith : 0 < c)]
      _ ≤ (c / 2 - 1 / 100) * A ^ 2 := mul_le_mul hc3 hsq_ge (by positivity) (by linarith)
  -- Shrink r₀ and δ so |u y (t₀ - τ) - qSeq m| ≤ ρ and (A + 1) √δ ≤ r₀ and δ ≤ min (t₀/2) (1/2)
  set Kdc := d + c + 2
  have hKdc_pos : 0 < Kdc := by dsimp [Kdc]; linarith
  set r₀ := min r₁ (Real.sqrt (ρ / (2 * Kdc)))
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (Real.sqrt_pos.mpr (by positivity))
  set δ := min (min δ₁ (min (t₀ / 2) (1 / 2)))
    (min (ρ / (2 * Kdc)) ((r₀ / (A + 1)) ^ 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos (lt_min (half_pos ht₀.1) (by norm_num)))
      (lt_min (by positivity) (sq_pos_of_pos (div_pos hr₀_pos (by linarith))))
  have hδ_le_δ₁ : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_lt_t₀ : δ < t₀ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (half_lt_self ht₀.1)
  have hδ_le_1 : δ ≤ 1 := by
    have : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hδ_ρ : δ ≤ ρ / (2 * Kdc) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_A : δ ≤ (r₀ / (A + 1)) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr₀_r₁ : r₀ ≤ r₁ := min_le_left _ _
  have hr₀_sq : r₀ ^ 2 ≤ ρ / (2 * Kdc) := by
    have h1 : r₀ ≤ Real.sqrt (ρ / (2 * Kdc)) := min_le_right _ _
    calc r₀ ^ 2 ≤ (Real.sqrt (ρ / (2 * Kdc))) ^ 2 := pow_le_pow_left₀ (le_of_lt hr₀_pos) h1 2
      _ = ρ / (2 * Kdc) := Real.sq_sqrt (by positivity)
  -- Explicit constants for the uniform upper bound B_const and singular coefficient cA
  set cA := wSeq m * Real.exp (-((A + 1) ^ 2 / 4)) / 8
  have hcA_pos : 0 < cA := div_pos (mul_pos (wSeq_pos m) (Real.exp_pos _)) (by norm_num)
  set C0 := 144 / r₀ ^ 2 + 150 * L * (d + c + 2)
  set B_const := 6 / t₀ + 4 + 6 * t₀ / δ + 4 + C0 * δ
  -- Choose explicit small h > 0 so the negative log-log term beats B_const - (c - 1)
  set S := (|B_const| + |c| + 10) / cA + |Real.log (1 - Real.log δ)| + 1
  have hS_pos : 0 < S := by positivity
  set h := min (min (h₁ / 2) (Real.sqrt (δ / 2))) (Real.exp (-Real.exp S))
  have hh_pos : 0 < h :=
    lt_min (lt_min (half_pos hh₁_pos) (Real.sqrt_pos.mpr (half_pos hδ_pos))) (Real.exp_pos _)
  have hh_lt_h₁ : h < h₁ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hh₁_pos)
  have hh2_lt_δ : h ^ 2 < δ := by
    have hle : h ≤ Real.sqrt (δ / 2) := le_trans (min_le_left _ _) (min_le_right _ _)
    calc h ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := pow_le_pow_left₀ (le_of_lt hh_pos) hle 2
      _ = δ / 2 := Real.sq_sqrt (by positivity)
      _ < δ := half_lt_self hδ_pos
  have hh_exp : h ≤ Real.exp (-Real.exp S) := min_le_right _ _
  -- Lower bound from u_{xx}(0, t₀) = c
  have hlow : c - 1 ≤ symDiff2 (fun x => u x t₀) h := hh₁ h hh_pos hh_lt_h₁
  -- Upper bound from Duhamel decomposition of symDiff2
  have hduh := duhamel_symDiff2 hsol h ⟨ht₀.1, le_of_lt ht₀.2⟩ m
  -- Piece 1: initial datum ≤ 6 / t₀
  have hinit_le : ∫ y : ℝ, symDiff2K t₀ h y * u0Fun y ≤ 6 / t₀ := by
    have hint : Integrable (fun y => symDiff2K t₀ h y * u0Fun y) := by
      refine (integrable_symDiff2K ht₀.1 h).abs.mono' ?_ ?_
      · have hc_sd : Continuous (symDiff2K t₀ h) := by
          unfold symDiff2K
          exact ((((heatK_continuous t₀).comp ((continuous_const (y := h)).sub continuous_id)).add
            ((heatK_continuous t₀).comp ((continuous_const (y := -h)).sub continuous_id))).sub
            (continuous_const.mul ((heatK_continuous t₀).comp continuous_neg))).div_const (h ^ 2)
        exact (hc_sd.mul u0Fun_continuous).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (u0Fun_abs_le_one y)
    calc ∫ y : ℝ, symDiff2K t₀ h y * u0Fun y
        ≤ ∫ y : ℝ, |symDiff2K t₀ h y| :=
          integral_mono hint (integrable_symDiff2K ht₀.1 h).abs fun y => by
            calc symDiff2K t₀ h y * u0Fun y ≤ |symDiff2K t₀ h y * u0Fun y| := le_abs_self _
              _ = |symDiff2K t₀ h y| * |u0Fun y| := abs_mul _ _
              _ ≤ |symDiff2K t₀ h y| :=
                  mul_le_of_le_one_right (abs_nonneg _) (u0Fun_abs_le_one y)
      _ ≤ 6 / t₀ := integral_abs_symDiff2K_le_six_div_tau ht₀.1 hh_pos
  -- Integrability of J τ := ∫ y, symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m)) on [0, t₀]
  let J : ℝ → ℝ := fun τ =>
    ∫ y : ℝ, symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m))
  have hJ_int : IntervalIntegrable J volume 0 t₀ := by
    have hG_h := duhamel_G_int hu_cont h ⟨ht₀.1, le_of_lt ht₀.2⟩
    have hG_nh := duhamel_G_int hu_cont (-h) ⟨ht₀.1, le_of_lt ht₀.2⟩
    have hG_0 := duhamel_G_int hu_cont 0 ⟨ht₀.1, le_of_lt ht₀.2⟩
    have hcomb_int : IntervalIntegrable
        (fun s => ((∫ y : ℝ, heatK (t₀ - s) (h - y) * fFun (u y s)) +
          (∫ y : ℝ, heatK (t₀ - s) (-h - y) * fFun (u y s)) -
          2 * (∫ y : ℝ, heatK (t₀ - s) (0 - y) * fFun (u y s))) / h ^ 2) volume 0 t₀ :=
      (((hG_h.add hG_nh).sub (hG_0.const_mul 2)).div_const (h ^ 2))
    have hrev := (hcomb_int.comp_sub_left t₀).symm
    simp only [sub_self, sub_zero, sub_sub_cancel] at hrev
    refine hrev.congr ?_
    intro τ hτ
    rw [Set.uIoc_of_le (le_of_lt ht₀.1)] at hτ
    have hτpos : 0 < τ := hτ.1
    have hts_mem : t₀ - τ ∈ Set.Icc 0 T := ⟨by linarith [hτ.2], by linarith [ht₀.2]⟩
    have huc : Continuous (fun y : ℝ => u y (t₀ - τ)) :=
      hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := t₀ - τ)))
        (fun y => ⟨trivial, hts_mem⟩)
    have hint_x : ∀ x : ℝ, Integrable (fun y : ℝ => heatK τ (x - y) * fFun (u y (t₀ - τ))) := by
      intro x
      refine (((integrable_heatK hτpos).comp_sub_left x).mul_const (2 : ℝ)).mono'
        ((((heatK_continuous τ).comp ((continuous_const (y := x)).sub continuous_id)).mul
          (fFun_continuous.comp huc)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτpos _),
          abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds _).1)]
      exact mul_le_mul_of_nonneg_left (fFun_bounds _).2 (heatK_nonneg hτpos _)
    have hcomb : ((∫ y : ℝ, heatK τ (h - y) * fFun (u y (t₀ - τ))) +
        (∫ y : ℝ, heatK τ (-h - y) * fFun (u y (t₀ - τ))) -
        2 * (∫ y : ℝ, heatK τ (0 - y) * fFun (u y (t₀ - τ)))) / h ^ 2 =
        ∫ y : ℝ, symDiff2K τ h y * fFun (u y (t₀ - τ)) := by
      have hsum : Integrable (fun y : ℝ => heatK τ (h - y) * fFun (u y (t₀ - τ)) +
          heatK τ (-h - y) * fFun (u y (t₀ - τ))) := (hint_x h).add (hint_x (-h))
      rw [← integral_add (hint_x h) (hint_x (-h)),
          ← integral_const_mul 2,
          ← integral_sub hsum ((hint_x 0).const_mul 2),
          ← integral_div]
      congr 1; ext y; unfold symDiff2K; rw [zero_sub]; ring
    have hint_sf : Integrable (fun y : ℝ => symDiff2K τ h y * fFun (u y (t₀ - τ))) := by
      refine (((integrable_symDiff2K hτpos h).abs).mul_const (2 : ℝ)).mono'
        ((((((heatK_continuous τ).comp ((continuous_const (y := h)).sub continuous_id)).add
          ((heatK_continuous τ).comp ((continuous_const (y := -h)).sub continuous_id))).sub
          (continuous_const.mul ((heatK_continuous τ).comp continuous_neg))).div_const (h ^ 2)).mul
          (fFun_continuous.comp huc)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (lt_of_lt_of_le zero_lt_one (fFun_bounds _).1)]
      exact mul_le_mul_of_nonneg_left (fFun_bounds _).2 (abs_nonneg _)
    dsimp [J]
    rw [hcomb, ← sub_zero (∫ y : ℝ, symDiff2K τ h y * fFun (u y (t₀ - τ))),
        ← show ∫ y : ℝ, symDiff2K τ h y * fFun (qSeq m) = 0 by
          rw [integral_mul_const, integral_symDiff2K_eq_zero hτpos h, zero_mul],
        ← integral_sub hint_sf ((integrable_symDiff2K hτpos h).mul_const (fFun (qSeq m)))]
    congr 1; ext y; ring
  have hJ_int1 : IntervalIntegrable J volume 0 (h ^ 2) :=
    hJ_int.mono_set (by rw [Set.uIcc_of_le (sq_nonneg h), Set.uIcc_of_le (le_of_lt ht₀.1)]
                        exact Set.Icc_subset_Icc le_rfl (le_of_lt (lt_trans hh2_lt_δ hδ_lt_t₀)))
  have hJ_int2 : IntervalIntegrable J volume (h ^ 2) δ :=
    hJ_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hh2_lt_δ), Set.uIcc_of_le (le_of_lt ht₀.1)]
                        exact Set.Icc_subset_Icc (sq_nonneg h) (le_of_lt hδ_lt_t₀))
  have hJ_int3 : IntervalIntegrable J volume δ t₀ :=
    hJ_int.mono_set (by rw [Set.uIcc_of_le (le_of_lt hδ_lt_t₀), Set.uIcc_of_le (le_of_lt ht₀.1)]
                        exact Set.Icc_subset_Icc (le_of_lt hδ_pos) le_rfl)
  have hJ_split : ∫ τ in (0 : ℝ)..t₀, J τ =
      (∫ τ in (0 : ℝ)..(h ^ 2), J τ) + (∫ τ in (h ^ 2)..δ, J τ) + (∫ τ in δ..t₀, J τ) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hJ_int1 hJ_int2,
        intervalIntegral.integral_add_adjacent_intervals (hJ_int1.trans hJ_int2) hJ_int3]
  -- Pointwise |J τ| ≤ ∫ |symDiff2K τ h| for τ ∈ (0, t₀]
  have hJ_abs_le : ∀ τ : ℝ, 0 < τ → τ ≤ t₀ → |J τ| ≤ ∫ y : ℝ, |symDiff2K τ h y| := by
    intro τ hτpos hτt
    have hts_mem : t₀ - τ ∈ Set.Icc 0 T := ⟨by linarith, by linarith [ht₀.2]⟩
    have huc : Continuous (fun y : ℝ => u y (t₀ - τ)) :=
      hu_cont.comp_continuous (continuous_id.prodMk (continuous_const (y := t₀ - τ)))
        (fun y => ⟨trivial, hts_mem⟩)
    have hφ_bd : ∀ y, |fFun (u y (t₀ - τ)) - fFun (qSeq m)| ≤ 1 := fun y => by
      obtain ⟨h1, h2⟩ := fFun_bounds (u y (t₀ - τ))
      obtain ⟨h3, h4⟩ := fFun_bounds (qSeq m)
      rw [abs_le]; constructor <;> linarith
    have hint_J : Integrable (fun y =>
        symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m))) := by
      refine (integrable_symDiff2K hτpos h).abs.mono' ?_ ?_
      · have hc_sd : Continuous (symDiff2K τ h) := by
          unfold symDiff2K
          exact ((((heatK_continuous τ).comp ((continuous_const (y := h)).sub continuous_id)).add
            ((heatK_continuous τ).comp ((continuous_const (y := -h)).sub continuous_id))).sub
            (continuous_const.mul ((heatK_continuous τ).comp continuous_neg))).div_const (h ^ 2)
        exact (hc_sd.mul ((fFun_continuous.comp huc).sub continuous_const)).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)
    calc |J τ| ≤ ∫ y : ℝ, |symDiff2K τ h y * (fFun (u y (t₀ - τ)) - fFun (qSeq m))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, |symDiff2K τ h y| :=
          integral_mono hint_J.abs (integrable_symDiff2K hτpos h).abs fun y => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)
  -- Piece 2: ∫_0^{h²} J τ ≤ 4
  have hpiece2 : ∫ τ in (0 : ℝ)..(h ^ 2), J τ ≤ 4 := by
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) (h ^ 2), ‖J τ‖ ≤ 4 / h ^ 2 := by
      intro τ hτ
      rw [Set.uIoc_of_le (sq_nonneg h)] at hτ
      rw [Real.norm_eq_abs]
      exact le_trans (hJ_abs_le τ hτ.1
          (le_of_lt (lt_of_le_of_lt hτ.2 (lt_trans hh2_lt_δ hδ_lt_t₀))))
        (integral_abs_symDiff2K_le_four_div_sq hτ.1 hh_pos)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (sq_pos_of_pos hh_pos)] at hnorm
    have heq : 4 / h ^ 2 * h ^ 2 = 4 := by field_simp [ne_of_gt hh_pos]
    linarith [le_abs_self (∫ τ in (0 : ℝ)..(h ^ 2), J τ)]
  -- Piece 3: ∫_δ^{t₀} J τ ≤ 6 * t₀ / δ
  have hpiece3 : ∫ τ in δ..t₀, J τ ≤ 6 * t₀ / δ := by
    have hbd : ∀ τ ∈ Set.uIoc δ t₀, ‖J τ‖ ≤ 6 / δ := by
      intro τ hτ
      rw [Set.uIoc_of_le (le_of_lt hδ_lt_t₀)] at hτ
      have hτpos : 0 < τ := lt_trans hδ_pos hτ.1
      rw [Real.norm_eq_abs]
      exact le_trans (hJ_abs_le τ hτpos hτ.2)
        (le_trans (integral_abs_symDiff2K_le_six_div_tau hτpos hh_pos)
          (div_le_div_of_nonneg_left (by norm_num) hδ_pos (le_of_lt hτ.1)))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt_t₀)] at hnorm
    have hle : (6 / δ) * (t₀ - δ) ≤ 6 * t₀ / δ := by
      have : (6 / δ) * (t₀ - δ) = 6 * t₀ / δ - 6 := by field_simp [ne_of_gt hδ_pos]
      linarith
    linarith [le_abs_self (∫ τ in δ..t₀, J τ)]
  -- Piece 4: ∫_{h²}^δ J τ ≤ 4 + C0 * δ - cA * (log (1 - log (h²)) - log (1 - log δ))
  have hpiece4 : ∫ τ in (h ^ 2)..δ, J τ ≤
      4 + C0 * δ - cA * (Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ)) := by
    let R : ℝ → ℝ := fun τ => 4 * h ^ 2 * (1 / τ ^ 2) + C0 - cA * (1 / (τ * (1 - Real.log τ)))
    have hR1 : IntervalIntegrable (fun τ : ℝ => (1 / τ ^ 2 : ℝ)) volume (h ^ 2) δ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hh2_lt_δ)]
      exact continuousOn_const.div (continuous_pow 2).continuousOn
        (fun τ hτ => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le (sq_pos_of_pos hh_pos) hτ.1)))
    have hR2 : IntervalIntegrable (fun τ : ℝ => 1 / (τ * (1 - Real.log τ))) volume (h ^ 2) δ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hh2_lt_δ)]
      refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub
        (Real.continuousOn_log.mono (fun τ hτ =>
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hh_pos) hτ.1))))) ?_
      intro τ hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le (sq_pos_of_pos hh_pos) hτ.1
      have hτ1 : τ ≤ 1 := le_trans hτ.2 hδ_le_1
      have hden : 0 < 1 - Real.log τ := by have := one_sub_log_pos hτ0 hτ1; linarith
      exact ne_of_gt (mul_pos hτ0 hden)
    have hR_int : IntervalIntegrable R volume (h ^ 2) δ :=
      ((hR1.const_mul (4 * h ^ 2)).add intervalIntegrable_const).sub (hR2.const_mul cA)
    have hpw_τ : ∀ τ ∈ Set.Icc (h ^ 2) δ, J τ ≤ R τ := by
      intro τ hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le (sq_pos_of_pos hh_pos) hτ.1
      have hτ1 : τ ≤ 1 := le_trans hτ.2 hδ_le_1
      have hτt : τ < t₀ := lt_of_le_of_lt hτ.2 hδ_lt_t₀
      have hA_in : (A + 1) * Real.sqrt τ ≤ r₀ := by
        have hsq : Real.sqrt τ ≤ r₀ / (A + 1) := by
          calc Real.sqrt τ ≤ Real.sqrt ((r₀ / (A + 1)) ^ 2) :=
                Real.sqrt_le_sqrt (le_trans hτ.2 hδ_A)
            _ = r₀ / (A + 1) := Real.sqrt_sq (div_nonneg (le_of_lt hr₀_pos) (by linarith))
        have := (le_div_iff₀' (show 0 < A + 1 by linarith)).mp hsq
        linarith
      have htay_τ : ∀ y : ℝ, |y| ≤ r₀ →
          |u y (t₀ - τ) - qSeq m - (-d * τ + (c / 2) * y ^ 2)| ≤ (1 / 100 : ℝ) * (τ + y ^ 2) := by
        intro y hy
        rw [← hu_eq]
        exact htay₁ y τ (le_trans hy hr₀_r₁) (le_of_lt hτ0) (le_trans hτ.2 hδ_le_δ₁)
      have hclose_τ : ∀ y : ℝ, |y| ≤ r₀ → |u y (t₀ - τ) - qSeq m| ≤ ρ := by
        intro y hy
        have ht := abs_le.mp (htay_τ y hy)
        have hy2 : y ^ 2 ≤ r₀ ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
        have hsum : τ + y ^ 2 ≤ ρ / Kdc := by
          have h1 : τ + y ^ 2 ≤ ρ / (2 * Kdc) + ρ / (2 * Kdc) :=
            add_le_add (le_trans hτ.2 hδ_ρ) (le_trans hy2 hr₀_sq)
          have hhalf : ρ / (2 * Kdc) + ρ / (2 * Kdc) = ρ / Kdc := by
            field_simp [ne_of_gt hKdc_pos]; ring
          linarith only [h1, hhalf]
        have habs : |u y (t₀ - τ) - qSeq m| ≤ Kdc * (τ + y ^ 2) := by
          dsimp [Kdc]; rw [abs_le]
          constructor <;> nlinarith only [ht.1, ht.2, hut_gt, huxx_gt, hτ0, sq_nonneg y]
        calc |u y (t₀ - τ) - qSeq m| ≤ Kdc * (τ + y ^ 2) := habs
          _ ≤ Kdc * (ρ / Kdc) := mul_le_mul_of_nonneg_left hsum (le_of_lt hKdc_pos)
          _ = ρ := mul_div_cancel₀ ρ (ne_of_gt hKdc_pos)
      have hsb := singular_spatial_upper_bound hu_cont ht₀ hut_gt huxx_gt hdc hL hr₀_pos
        hA2 hA_quad hτ0 hτ1 hτt hh_pos hA_in htay_τ hclose_τ hlip
      have hReq : R τ = 4 * h ^ 2 / τ ^ 2 + C0 - cA / (τ * (1 - Real.log τ)) := by
        dsimp [R]; ring
      rw [hReq]; exact hsb
    calc ∫ τ in (h ^ 2)..δ, J τ ≤ ∫ τ in (h ^ 2)..δ, R τ :=
          intervalIntegral.integral_mono_on (le_of_lt hh2_lt_δ) hJ_int2 hR_int hpw_τ
      _ = 4 * h ^ 2 * (∫ τ in (h ^ 2)..δ, (1 / τ ^ 2 : ℝ)) + (∫ τ in (h ^ 2)..δ, C0) -
          cA * (∫ τ in (h ^ 2)..δ, (1 / (τ * (1 - Real.log τ)))) := by
          dsimp [R]
          have hR1c : IntervalIntegrable (fun τ : ℝ => 4 * h ^ 2 * (1 / τ ^ 2) + C0)
              volume (h ^ 2) δ := (hR1.const_mul (4 * h ^ 2)).add intervalIntegrable_const
          rw [intervalIntegral.integral_sub hR1c (hR2.const_mul cA),
              intervalIntegral.integral_add (hR1.const_mul (4 * h ^ 2)) intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = 4 * h ^ 2 * (1 / h ^ 2 - 1 / δ) + (δ - h ^ 2) * C0 -
          cA * (Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ)) := by
          rw [integral_inv_sq (sq_pos_of_pos hh_pos) (le_of_lt hh2_lt_δ),
              intervalIntegral.integral_const, smul_eq_mul,
              integral_log_singular (sq_pos_of_pos hh_pos) (le_of_lt hh2_lt_δ) hδ_le_1]
      _ ≤ 4 + C0 * δ - cA * (Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ)) := by
          have h1 : 4 * h ^ 2 * (1 / h ^ 2 - 1 / δ) ≤ 4 := by
            have heq : 4 * h ^ 2 * (1 / h ^ 2 - 1 / δ) = 4 - 4 * h ^ 2 / δ := by
              field_simp [ne_of_gt hh_pos, ne_of_gt hδ_pos]
            have hnn : (0 : ℝ) ≤ 4 * h ^ 2 / δ := by positivity
            linarith only [heq, hnn]
          have h2 : (δ - h ^ 2) * C0 ≤ C0 * δ := by
            have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
            nlinarith only [hC0, sq_nonneg h]
          linarith only [h1, h2]
  -- Combine all four pieces: c - 1 ≤ B_const - cA * (log (1 - log (h²)) - log (1 - log δ))
  have hcomb : c - 1 ≤ B_const -
      cA * (Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ)) := by
    have hduh' : symDiff2 (fun x => u x t₀) h =
        (∫ y : ℝ, symDiff2K t₀ h y * u0Fun y) + ∫ τ in (0 : ℝ)..t₀, J τ := hduh
    rw [hduh', hJ_split] at hlow
    dsimp [B_const]
    linarith only [hlow, hinit_le, hpiece2, hpiece3, hpiece4]
  -- Show log (1 - log (h²)) ≥ S, giving contradiction!
  have hlog_ge : S ≤ Real.log (1 - Real.log (h ^ 2)) := by
    have hh2_le : h ^ 2 ≤ Real.exp (-Real.exp S) := by
      have h1 : h ^ 2 ≤ (Real.exp (-Real.exp S)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hh_pos) hh_exp 2
      have h2 : (Real.exp (-Real.exp S)) ^ 2 = Real.exp (-2 * Real.exp S) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-2 * Real.exp S) ≤ Real.exp (-Real.exp S) :=
        Real.exp_le_exp.mpr (by linarith only [Real.exp_pos S])
      exact le_trans h1 (by rwa [h2])
    have hlog_h2 : Real.log (h ^ 2) ≤ -Real.exp S := by
      calc Real.log (h ^ 2) ≤ Real.log (Real.exp (-Real.exp S)) :=
            Real.log_le_log (sq_pos_of_pos hh_pos) hh2_le
        _ = -Real.exp S := Real.log_exp _
    have h1sub : Real.exp S ≤ 1 - Real.log (h ^ 2) := by linarith only [hlog_h2]
    calc S = Real.log (Real.exp S) := (Real.log_exp S).symm
      _ ≤ Real.log (1 - Real.log (h ^ 2)) := Real.log_le_log (Real.exp_pos S) h1sub
  have hblow : |B_const| + |c| + 10 ≤
      cA * (Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ)) := by
    have hdiff_ge : (|B_const| + |c| + 10) / cA ≤
        Real.log (1 - Real.log (h ^ 2)) - Real.log (1 - Real.log δ) := by
      have habs_d := le_abs_self (Real.log (1 - Real.log δ))
      dsimp [S] at hlog_ge
      linarith only [hlog_ge, habs_d]
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge (le_of_lt hcA_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hcA_pos)] at hmul
  linarith only [hcomb, hblow, le_abs_self B_const, neg_abs_le c]

end OMA.MO132585Proof

/-- Refutation of local classical existence for nowhere-Hölder continuous reactions. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132585.main) := by
  intro hmain
  obtain ⟨T, hT, u, hsol⟩ := hmain
    OMA.MO132585Proof.u0Fun OMA.MO132585Proof.fFun
    OMA.MO132585Proof.u0Fun_continuous OMA.MO132585Proof.u0Fun_bounded
    OMA.MO132585Proof.fFun_continuous OMA.MO132585Proof.fFun_bounded
    OMA.MO132585Proof.fFun_nowhere_holder
  exact OMA.MO132585Proof.no_classical_solution hT hsol
