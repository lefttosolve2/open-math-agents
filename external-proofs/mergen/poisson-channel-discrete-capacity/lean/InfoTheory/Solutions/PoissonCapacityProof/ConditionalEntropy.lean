import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.InformationTheory.KullbackLeibler.KLFun

open scoped BigOperators Topology
open Filter Real Set

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity InformationTheory

lemma fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

lemma poisson_formula (x : ℝ) (n : ℕ) :
    poissonTrans 0 x n = Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
  simp [poissonTrans, fact_eq_factorial]

lemma poisson_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ poissonTrans 0 x n := by
  rw [poisson_formula]
  positivity

lemma poisson_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < poissonTrans 0 x n := by
  rw [poisson_formula]
  positivity

lemma poisson_hasSum_one {x : ℝ} (_hx : 0 ≤ x) :
    HasSum (poissonTrans 0 x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  change HasSum (fun n : ℕ ↦ poissonTrans 0 x n) 1
  simpa [poisson_formula, mul_div_assoc, ← Real.exp_eq_exp_ℝ, ← Real.exp_add] using h

lemma poisson_hasSum_factorialMoment {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n.descFactorial k : ℝ)) (x ^ k) := by
  have hzero : (∑ n ∈ Finset.range k, poissonTrans 0 x n * (n.descFactorial k : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
  apply (hasSum_nat_add_iff' k).mp
  rw [hzero, sub_zero]
  have hshift (n : ℕ) :
      poissonTrans 0 x (n + k) * ((n + k).descFactorial k : ℝ) =
        poissonTrans 0 x n * x ^ k := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel_right] at h
    rw [poisson_formula, poisson_formula, ← h, Nat.cast_mul, pow_add]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hdesc : (((n + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left k n))
    field_simp
  simpa only [hshift, one_mul] using (poisson_hasSum_one hx).mul_right (x ^ k)

lemma poisson_hasSum_mean {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ)) x := by
  simpa using poisson_hasSum_factorialMoment hx 1

lemma poisson_hasSum_rawMoment {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ k)
      (∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * x ^ j) := by
  have h := hasSum_sum (s := Finset.range (k + 1))
    (fun j _ ↦ (poisson_hasSum_factorialMoment hx j).mul_left (Nat.stirlingSecond k j : ℝ))
  convert h using 1
  ext n
  have hpow : (n : ℝ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  simp only [hpow, Finset.mul_sum, mul_left_comm]

lemma poisson_hasSum_second {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 2) (x ^ 2 + x) := by
  convert poisson_hasSum_rawMoment hx 2 using 1
  simp [Finset.sum_range_succ, Nat.stirlingSecond]
  ring

lemma poisson_hasSum_third {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 3) (x ^ 3 + 3 * x ^ 2 + x) := by
  convert poisson_hasSum_rawMoment hx 3 using 1
  simp [Finset.sum_range_succ, Nat.stirlingSecond]
  ring

lemma poisson_hasSum_fourth {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 4)
      (x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x) := by
  convert poisson_hasSum_rawMoment hx 4 using 1
  simp [Finset.sum_range_succ, Nat.stirlingSecond]
  ring

lemma poisson_hasSum_variance {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * ((n : ℝ) - x) ^ 2) x := by
  have h := ((poisson_hasSum_second hx).sub
    ((poisson_hasSum_mean hx).mul_left (2 * x))).add
    ((poisson_hasSum_one hx).mul_left (x ^ 2))
  convert h using 1
  · ext n
    ring
  · ring

lemma poisson_hasSum_fourthCentral {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * ((n : ℝ) - x) ^ 4) (x + 3 * x ^ 2) := by
  have h := ((((poisson_hasSum_fourth hx).sub
    ((poisson_hasSum_third hx).mul_left (4 * x))).add
    ((poisson_hasSum_second hx).mul_left (6 * x ^ 2))).sub
    ((poisson_hasSum_mean hx).mul_left (4 * x ^ 3))).add
    ((poisson_hasSum_one hx).mul_left (x ^ 4))
  convert h using 1
  · ext n
    ring
  · ring

lemma poisson_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (poissonTrans 0 x n) = -x + (n : ℝ) * Real.log x - Real.log n.factorial := by
  rw [poisson_formula, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]

private lemma log_factorial_nonneg (n : ℕ) :
    0 ≤ Real.log n.factorial := Real.log_nonneg (by exact_mod_cast n.factorial_pos)

private lemma log_factorial_le_sq (n : ℕ) :
    Real.log n.factorial ≤ (n : ℝ) ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = (n : ℝ) * Real.log n := Real.log_pow _ _
    _ ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hpos]) hpos.le

lemma poisson_entropy_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n ↦ negPLogP (poissonTrans 0 x n)) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · apply summable_zero.congr
    rintro (n | n)
    · simp [poisson_formula, negPLogP, log2]
    · simp [poisson_formula, negPLogP]
  have hfac : Summable (fun n ↦ poissonTrans 0 x n * Real.log n.factorial) :=
    (poisson_hasSum_second hx).summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (poisson_nonneg hx n) (log_factorial_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_left (log_factorial_le_sq n) (poisson_nonneg hx n))
  have hs := ((poisson_hasSum_one hx).summable.mul_right x).sub
    ((poisson_hasSum_mean hx).summable.mul_right (Real.log x))
  apply ((hs.add hfac).mul_right (Real.log 2)⁻¹).congr
  intro n
  rw [negPLogP, ite_eq_right (not_le.mpr (poisson_pos hpos n)), log2, poisson_log hpos]
  ring

lemma abs_log_le_mul_abs_sub_one {s : ℝ} (hs : 1 / 2 ≤ s) :
    |Real.log s| ≤ 2 * |s - 1| := by
  have hs0 : 0 < s := by linarith
  rcases le_total 1 s with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.log_le_sub_one_of_pos hs0]
  · rw [abs_of_nonpos (Real.log_nonpos hs0.le h), abs_of_nonpos (sub_nonpos.mpr h)]
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [Real.log_inv] at h₁
    have h₂ : s⁻¹ - 1 ≤ 2 * -(s - 1) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hs0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
    exact h₁.trans h₂

lemma abs_log_poisson_ratio_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    |Real.log (max (n : ℝ) 1 / x)| ≤
      (1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hpoly : 0 ≤ ((n : ℝ) - x) ^ 2 / x := by positivity
  by_cases hn : x / 2 ≤ (n : ℝ)
  · have hn1 : 1 ≤ (n : ℝ) := by linarith
    rw [max_eq_left hn1]
    calc
      |Real.log ((n : ℝ) / x)| ≤ 2 * |(n : ℝ) / x - 1| :=
        abs_log_le_mul_abs_sub_one (by rw [le_div_iff₀ hx0]; linarith)
      _ ≤ (1 + (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
        rw [show (n : ℝ) / x - 1 = ((n : ℝ) - x) / x by field_simp, abs_div,
          abs_of_pos hx0, le_div_iff₀ hs]
        have hsquare := sq_nonneg (|(n : ℝ) - x| - Real.sqrt x)
        rw [sub_sq, sq_abs, hsq] at hsquare
        apply (mul_le_mul_iff_of_pos_right hx0).mp
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs.le
  · have hratio : max (n : ℝ) 1 / x ≤ 1 := by
      rw [div_le_iff₀ hx0, one_mul]
      exact max_le (by linarith) (by linarith)
    have hm : 0 < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) hratio), Real.log_div hm.ne' hx0.ne']
    have hl : Real.log (max (n : ℝ) 1) ≥ 0 := Real.log_nonneg (le_max_right _ _)
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
        Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have hdn : x ^ 2 ≤ 4 * ((n : ℝ) - x) ^ 2 := by
      have ha : 0 ≤ x - 2 * (n : ℝ) := by linarith
      have hb : 0 ≤ 3 * x - 2 * (n : ℝ) := by linarith
      nlinarith [mul_nonneg ha hb]
    have hscale : 2 * Real.sqrt x ≤ (1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
      rw [le_div_iff₀ hs]
      rw [mul_assoc, ← pow_two, hsq]
      apply (mul_le_mul_iff_of_pos_right hx0).mp
      field_simp
      nlinarith
    linarith

lemma poisson_abs_log_ratio_sum_le {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) ∧
    (∑' n : ℕ, poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) ≤ 9 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx' := hx0.le
  have h := ((poisson_hasSum_one hx').add
    ((poisson_hasSum_variance hx').mul_right (8 / x))).mul_right (Real.sqrt x)⁻¹
  have h' : HasSum (fun n : ℕ ↦ poissonTrans 0 x n *
      ((1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x)) (9 / Real.sqrt x) := by
    convert h using 1
    · ext n
      ring
    · field_simp
      norm_num
  have hle (n : ℕ) := mul_le_mul_of_nonneg_left (abs_log_poisson_ratio_le hx n) (poisson_nonneg hx' n)
  have hs : Summable (fun n : ℕ ↦ poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) :=
    h'.summable.of_nonneg_of_le (fun n ↦ mul_nonneg (poisson_nonneg hx' n) (abs_nonneg _)) hle
  exact ⟨hs, h'.tsum_eq ▸ hs.tsum_le_tsum hle h'.summable⟩

lemma poisson_log_ratio_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n *
      Real.log (max (n : ℝ) 1 / x)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ ↦ 9 / Real.sqrt x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 9)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have h := poisson_abs_log_ratio_sum_le hx
  have hx0 : 0 ≤ x := by linarith
  calc
    _ ≤ ∑' n : ℕ, |poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)| := by
      have hs : Summable (fun n : ℕ ↦ ‖poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)‖) := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx0 _)] using h.1
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    _ ≤ _ := by simpa only [abs_mul, abs_of_nonneg (poisson_nonneg hx0 _)] using h.2

lemma abs_log_sub_sub_one_le {u : ℝ} (hu : 1 / 2 ≤ u) :
    |Real.log u - (u - 1)| ≤ 2 * (u - 1) ^ 2 := by
  have hpos : 0 < u := by linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hpos))]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  calc
    -(Real.log u - (u - 1)) ≤ u - 2 + u⁻¹ := by linarith
    _ = (u - 1) ^ 2 / u := by field_simp; ring
    _ ≤ 2 * (u - 1) ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg (show 0 ≤ 2 * u - 1 by linarith) (sq_nonneg (u - 1))]

lemma abs_klFun_sub_quadratic_le {u : ℝ} (hu : 0 ≤ u) :
    |klFun u - (u - 1) ^ 2 / 2| ≤ 2 * |u - 1| ^ 3 := by
  by_cases hhalf : 1 / 2 ≤ u
  · let f (t : ℝ) : ℝ := klFun t - (t - 1) ^ 2 / 2
    let s : Set ℝ := Icc (min 1 u) (max 1 u)
    have hs (t : ℝ) (ht : t ∈ s) : 1 / 2 ≤ t :=
      le_trans (le_min (by norm_num) hhalf) ht.1
    have hderiv (t : ℝ) (ht : t ∈ s) :
        HasDerivWithinAt f (Real.log t - (t - 1)) s t := by
      apply HasDerivAt.hasDerivWithinAt
      have ht0 : 0 < t := by linarith [hs t ht]
      convert (hasDerivAt_klFun ht0.ne').sub
        ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2) using 1
      · rfl
      · simp [id]
    have hbound (t : ℝ) (ht : t ∈ s) :
        ‖Real.log t - (t - 1)‖ ≤ 2 * |u - 1| ^ 2 := by
      rw [Real.norm_eq_abs]
      apply (abs_log_sub_sub_one_le (hs t ht)).trans
      rw [← sq_abs (t - 1)]
      have htu : |t - 1| ≤ |u - 1| := by
        rcases le_total 1 u with h | h
        · have ht₁ := ht.1
          have ht₂ := ht.2
          change min 1 u ≤ t at ht₁
          change t ≤ max 1 u at ht₂
          rw [min_eq_left h] at ht₁
          rw [max_eq_right h] at ht₂
          rw [abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith
        · have ht₁ := ht.1
          have ht₂ := ht.2
          change min 1 u ≤ t at ht₁
          change t ≤ max 1 u at ht₂
          rw [min_eq_right h] at ht₁
          rw [max_eq_left h] at ht₂
          rw [abs_of_nonpos (sub_nonpos.mpr ht₂), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith
      gcongr
    have hmvt := (convex_Icc (min 1 u) (max 1 u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (show (1 : ℝ) ∈ s from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show u ∈ s from ⟨min_le_right _ _, le_max_right _ _⟩)
    simpa [f, klFun_one, Real.norm_eq_abs, pow_succ, mul_assoc] using hmvt
  · have hupper : klFun u ≤ (u - 1) ^ 2 := by
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp [klFun_zero]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hupos) hu
      unfold klFun
      nlinarith
    have hlower := klFun_nonneg hu
    have habs : 1 / 2 ≤ |u - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc
      _ ≤ (u - 1) ^ 2 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := by
        rw [← sq_abs (u - 1), pow_succ]
        nlinarith [mul_nonneg (show 0 ≤ 2 * |u - 1| - 1 / 2 by linarith)
          (sq_nonneg |u - 1|)]

private lemma poisson_compare {x c : ℝ} {f g : ℕ → ℝ} (hx : 0 ≤ x)
    (hfg : ∀ n, |f n| ≤ g n) (hg : HasSum (fun n ↦ poissonTrans 0 x n * g n) c) :
    Summable (fun n ↦ poissonTrans 0 x n * f n) ∧
      |∑' n : ℕ, poissonTrans 0 x n * f n| ≤ c := by
  have h (n : ℕ) : ‖poissonTrans 0 x n * f n‖ ≤ poissonTrans 0 x n * g n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx n)]
    exact mul_le_mul_of_nonneg_left (hfg n) (poisson_nonneg hx n)
  exact ⟨hg.summable.of_norm_bounded h, by simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hg h⟩

/-- Poisson expectations reproduce the limit of each convergent real sequence. -/
lemma poisson_tendsto_tsum_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * a n) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun n ↦ a n - L) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := L))
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hdiff).exists_norm_le
  have hM' (n : ℕ) : |a n - L| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (a n - L) (mem_range_self n)
  have hM0 : 0 ≤ M := (abs_nonneg (a 0 - L)).trans (hM' 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by positivity)
  have hdecay : Tendsto (fun x : ℝ ↦ 4 * M / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul (4 * M)
  filter_upwards [Filter.eventually_ge_atTop (2 * (N : ℝ) + 2),
    hdecay.eventually_lt_const (show 0 < ε / 2 by positivity)] with x hx hsmall
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hbound (n : ℕ) : |a n - L| ≤ ε / 2 + (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by
    by_cases hn : N ≤ n
    · have habs : |a n - L| < ε / 2 := by simpa [Real.dist_eq] using hN n hn
      have hp : 0 ≤ (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by positivity
      linarith
    · have hn' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      have ha : 0 ≤ x - 2 * (n : ℝ) := by linarith
      have hb : 0 ≤ 3 * x - 2 * (n : ℝ) := by linarith
      have hsq : x ^ 2 ≤ 4 * ((n : ℝ) - x) ^ 2 := by
        nlinarith [mul_nonneg ha hb]
      calc
        |a n - L| ≤ M := hM' n
        _ ≤ (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < x ^ 2)]
          nlinarith [mul_le_mul_of_nonneg_left hsq hM0]
        _ ≤ _ := by linarith
  have hs := ((poisson_hasSum_one hx0.le).mul_right (ε / 2)).add
    ((poisson_hasSum_variance hx0.le).mul_right (4 * M / x ^ 2))
  have hmajor : HasSum (fun n ↦ poissonTrans 0 x n *
      (ε / 2 + (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2)) (ε / 2 + 4 * M / x) := by
    convert hs using 1
    · ext n
      ring
    · field_simp
  have hcomp := poisson_compare hx0.le hbound hmajor
  have hconst := (poisson_hasSum_one hx0.le).mul_right L
  have hsum : HasSum (fun n ↦ poissonTrans 0 x n * a n)
      ((∑' n : ℕ, poissonTrans 0 x n * (a n - L)) + L) := by
    convert hcomp.1.hasSum.add hconst using 1
    · ext n
      ring
    · ring
  rw [Real.dist_eq, hsum.tsum_eq, add_sub_cancel_right]
  linarith [hcomp.2]

noncomputable def poissonStirlingTerm (n : ℕ) : ℝ :=
  if n = 0 then -(Real.log 2) / 2 else Real.log (Stirling.stirlingSeq n)

lemma poisson_stirling_term_tendsto :
    Tendsto poissonStirlingTerm atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have hp : 0 < Real.sqrt Real.pi := by positivity
  have h := (Real.continuousAt_log hp.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  simp [poissonStirlingTerm, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)]

lemma poisson_stirling_expectation_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * poissonStirlingTerm n) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
  poisson_tendsto_tsum_of_tendsto poisson_stirling_term_tendsto


private noncomputable def standardizedCount (x : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - x) / Real.sqrt x

private lemma poisson_hasSum_standardized_second {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ poissonTrans 0 x n * standardizedCount x n ^ 2) 1 := by
  have h := (poisson_hasSum_variance hx.le).mul_right (x⁻¹)
  have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  convert h using 1
  · ext n
    rw [standardizedCount, div_pow, hs, div_eq_mul_inv, ← mul_assoc]
  · exact (mul_inv_cancel₀ hx.ne').symm

private lemma poisson_hasSum_standardized_fourth {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ poissonTrans 0 x n * standardizedCount x n ^ 4) (3 + x⁻¹) := by
  have h := (poisson_hasSum_fourthCentral hx.le).mul_right ((x ^ 2)⁻¹)
  have hs : (Real.sqrt x) ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx.le]
  convert h using 1
  · ext n
    rw [standardizedCount, div_pow, hs, div_eq_mul_inv, ← mul_assoc]
  · field_simp
    ring

private lemma poisson_kl_quadratic_error_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2| ≤
      (2 / Real.sqrt x) * (standardizedCount x n ^ 2 + standardizedCount x n ^ 4) := by
  let z := standardizedCount x n
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hz : (n : ℝ) / x - 1 = z / Real.sqrt x := by
    rw [show z = ((n : ℝ) - x) / Real.sqrt x by rfl, div_div, ← pow_two, hs2]
    field_simp
  have hz2 : z ^ 2 = x * ((n : ℝ) / x - 1) ^ 2 := by
    rw [hz, div_pow, hs2]
    field_simp
  have habs : x * |(n : ℝ) / x - 1| ^ 3 = |z| ^ 3 / Real.sqrt x := by
    rw [hz, abs_div, abs_of_nonneg hs.le, div_pow, pow_succ (Real.sqrt x) 2, hs2]
    field_simp
  change |x * klFun ((n : ℝ) / x) - z ^ 2 / 2| ≤
    (2 / Real.sqrt x) * (z ^ 2 + z ^ 4)
  calc
    _ = |x * (klFun ((n : ℝ) / x) - ((n : ℝ) / x - 1) ^ 2 / 2)| := by
      rw [hz2]
      congr 1
      ring
    _ = x * |klFun ((n : ℝ) / x) - ((n : ℝ) / x - 1) ^ 2 / 2| := by
      rw [abs_mul, abs_of_pos hx]
    _ ≤ x * (2 * |(n : ℝ) / x - 1| ^ 3) :=
      mul_le_mul_of_nonneg_left (abs_klFun_sub_quadratic_le (by positivity)) hx.le
    _ = (2 / Real.sqrt x) * |z| ^ 3 := by
      rw [← mul_left_comm, habs]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : |z| ≤ 1 + |z| ^ 2 := by
        nlinarith [sq_nonneg (|z| - 1 / 2)]
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg |z|)
      have h4 : |z| ^ 4 = z ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      nlinarith only [h', sq_abs z, h4]

private lemma poisson_kl_quadratic_error_sum {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) ∧
    |∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)| ≤
        (2 / Real.sqrt x) * (4 + x⁻¹) := by
  have h := ((poisson_hasSum_standardized_second hx).add
    (poisson_hasSum_standardized_fourth hx)).mul_left (2 / Real.sqrt x)
  have hm : HasSum (fun n ↦ poissonTrans 0 x n *
      ((2 / Real.sqrt x) * (standardizedCount x n ^ 2 + standardizedCount x n ^ 4)))
      ((2 / Real.sqrt x) * (4 + x⁻¹)) := by
    convert h using 1
    · ext n
      ring
    · ring
  exact poisson_compare hx.le (poisson_kl_quadratic_error_bound hx) hm

private lemma poisson_kl_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)))
      ((∑' n : ℕ, poissonTrans 0 x n *
        (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) + 1 / 2) := by
  have h := (poisson_kl_quadratic_error_sum hx).1.hasSum.add
    ((poisson_hasSum_standardized_second hx).mul_right (1 / 2))
  convert h using 1
  · ext n
    ring
  · ring

lemma poisson_kl_expectation_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)))
      atTop (𝓝 (1 / 2)) := by
  have hl : Tendsto (fun x : ℝ ↦ (2 / Real.sqrt x) * (4 + x⁻¹)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2
    have h₂ : Tendsto (fun x : ℝ ↦ 4 + x⁻¹) atTop (𝓝 4) := by
      simpa using
        (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_add 4
    simpa using h₁.mul h₂
  have hErr : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) ?_ hl
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (poisson_kl_quadratic_error_sum hx).2
  have hLimit : Tendsto (fun x : ℝ ↦ (∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) + 1 / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [zero_add] using hErr.add_const (1 / 2 : ℝ)
  apply hLimit.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (poisson_kl_hasSum hx).tsum_eq.symm



private lemma poisson_entropy_summand_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    -Real.log (poissonTrans 0 x n) - Real.log x / 2 =
      x * klFun ((n : ℝ) / x) + Real.log (max (n : ℝ) 1 / x) / 2 +
        Real.log 2 / 2 + poissonStirlingTerm n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [poisson_log hx, klFun_zero, poissonStirlingTerm, one_div, Real.log_inv]
    ring
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [poisson_log hx, klFun_apply, poissonStirlingTerm, ite_eq_right hn.ne',
    max_eq_left hn1, Real.log_div hn0.ne' hx.ne', Stirling.log_stirlingSeq_formula,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne',
    Real.log_div hn0.ne' (Real.exp_ne_zero 1), Real.log_exp]
  field_simp
  ring

lemma poisson_entropy_nats_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (-Real.log (poissonTrans 0 x n)))
      (Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n))) := by
  have h := (poisson_entropy_summable hx.le).hasSum.mul_left (Real.log 2)
  convert h using 1
  ext n
  rw [negPLogP, ite_eq_right (not_le.mpr (poisson_pos hx n)), log2]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

private lemma poisson_log_ratio_summable {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (poisson_nonneg (by linarith : 0 ≤ x) _)] using (poisson_abs_log_ratio_sum_le hx).1

private lemma poisson_stirling_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * poissonStirlingTerm n) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ poisson_stirling_term_tendsto).exists_norm_le
  exact (poisson_compare hx
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hM _ (mem_range_self n))
    ((poisson_hasSum_one hx).mul_right M)).1

private lemma poisson_entropy_eq {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n)) - Real.log x / 2 =
      (∑' n : ℕ, poissonTrans 0 x n * (x * klFun ((n : ℝ) / x))) +
      (∑' n : ℕ, poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)) / 2 +
      Real.log 2 / 2 + (∑' n : ℕ, poissonTrans 0 x n * poissonStirlingTerm n) := by
  have hx0 : 0 < x := by linarith
  have h₁ := (poisson_entropy_nats_hasSum hx0).sub
    ((poisson_hasSum_one hx0.le).mul_right (Real.log x / 2))
  have h₂ := ((((poisson_kl_hasSum hx0).summable.hasSum).add
    ((poisson_log_ratio_summable hx).hasSum.mul_right (1 / 2))).add
    ((poisson_hasSum_one hx0.le).mul_right (Real.log 2 / 2))).add
    (poisson_stirling_summable hx0.le).hasSum
  have heq : (fun n : ℕ ↦ poissonTrans 0 x n * (-Real.log (poissonTrans 0 x n)) -
      poissonTrans 0 x n * (Real.log x / 2)) =
    fun n : ℕ ↦ poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)) +
      poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x) * (1 / 2) +
      poissonTrans 0 x n * (Real.log 2 / 2) + poissonTrans 0 x n * poissonStirlingTerm n := by
    ext n
    rw [← mul_sub, poisson_entropy_summand_eq hx0 n]
    ring
  rw [heq] at h₁
  have h := h₁.unique h₂
  simp only [one_mul] at h
  rw [h]
  ring

/-- The conditional entropy in the frozen statement, converted to nats, has the
sharp Poisson asymptotic at zero dark current. -/
lemma poisson_entropy_tendsto :
    Tendsto (fun x : ℝ ↦ Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n)) -
      Real.log x / 2) atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have h := ((poisson_kl_expectation_tendsto.add
    (poisson_log_ratio_tendsto.div_const 2)).add_const (Real.log 2 / 2)).add
    poisson_stirling_expectation_tendsto
  have hconst : 1 / 2 + 0 / 2 + Real.log 2 / 2 + Real.log (Real.sqrt Real.pi) =
      (Real.log (2 * Real.pi) + 1) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_ne_zero]
    ring
  rw [hconst] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  exact (poisson_entropy_eq hx).symm

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
