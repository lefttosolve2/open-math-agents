-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Truncating the second Mellin moment grid

The infinite grid has spacing `1/80`. The second-derivative certificate for
234446.a1 retains the points with `|x| ≤ 11`. On the positive tail, the
real-axis Fourier bound gives a multiple of `exp(x)^3 exp(-exp(x)/78)`.
This majorant decreases past 11, so the weighted tail sum is at most its
integral. The change of variables `t = exp(x)` then gives a bound below
`10^(-250)` for both tails together.
-/

open Complex Filter MeasureTheory Set
open scoped Topology BigOperators

namespace LeftToSolve.BSD

noncomputable section

/-- The real-axis majorant for the truncated second-moment grid. -/
def mellinGridMajorant (x : ℝ) : ℝ :=
  2 * 79 ^ 2 * (Real.exp x) ^ 3 * Real.exp (-Real.exp x / 78)

private theorem exp_eleven_gt : (50000 : ℝ) < Real.exp 11 := by
  have exp_one : (27 / 10 : ℝ) < Real.exp 1 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1 : ℝ)) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  calc
    (50000 : ℝ) < (27 / 10) ^ 11 := by norm_num
    _ < Real.exp 1 ^ 11 := pow_lt_pow_left₀ exp_one (by norm_num) (by decide)
    _ = Real.exp 11 := by simp [← Real.exp_nat_mul]

private theorem exp_tail_gt : (10 : ℝ) ^ 270 < Real.exp 625 := by
  have exp_small : 10 < Real.exp (2303 / 1000) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2303 / 1000 : ℝ)) 23)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  calc
    (10 : ℝ) ^ 270 < (Real.exp (2303 / 1000)) ^ 270 :=
      pow_lt_pow_left₀ exp_small (by norm_num) (by decide)
    _ = Real.exp (270 * (2303 / 1000)) := by
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (2303 / 1000) 270).symm
    _ < Real.exp 625 := Real.exp_lt_exp.mpr (by norm_num)

private theorem mellinGridMajorant_nonneg (x : ℝ) : 0 ≤ mellinGridMajorant x := by
  unfold mellinGridMajorant
  positivity

private theorem mellinGridMajorant_antitone : AntitoneOn mellinGridMajorant (Ici (11 : ℝ)) := by
  have hdecay (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 3 * Real.exp (-u / 78))
      (t ^ 2 * Real.exp (-t / 78) * (3 - t / 78)) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / 78) (-1 / 78) t :=
      ((hasDerivAt_id t).neg).div_const 78
    have value : t ^ 2 * Real.exp (-t / 78) * (3 - t / 78) =
        (3 : ℝ) * t ^ (3 - 1 : ℕ) * Real.exp (-t / 78) +
          t ^ 3 * (Real.exp (-t / 78) * (-1 / 78)) := by
      norm_num
      ring
    rw [value]
    exact (hasDerivAt_pow 3 t).mul hlin.exp
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ 3 * Real.exp (-t / 78)) (Ici (50000 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun t _ ↦ (hdecay t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdecay t).deriv]
      have ht' : 50000 ≤ t := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  intro x hx y hy hxy
  have hx' : 50000 ≤ Real.exp x := exp_eleven_gt.le.trans (Real.exp_le_exp.mpr hx)
  have hy' : 50000 ≤ Real.exp y := exp_eleven_gt.le.trans (Real.exp_le_exp.mpr hy)
  unfold mellinGridMajorant
  have h := mul_le_mul_of_nonneg_left (hanti hx' hy' (Real.exp_le_exp.mpr hxy))
    (by norm_num : (0 : ℝ) ≤ 2 * 79 ^ 2)
  convert h using 1 <;> ring

private def tailWeight (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t / 78)

private theorem tailWeight_bound (t : ℝ) (ht : 0 ≤ t) :
    tailWeight t ≤ (2 * 3120 ^ 2) * Real.exp ((-1 / 80 : ℝ) * t) := by
  have hTaylor := Real.pow_div_factorial_le_exp (x := t / 3120) (div_nonneg ht (by norm_num)) 2
  have hquad : t ^ 2 ≤ (2 * 3120 ^ 2) * Real.exp (t / 3120) := by
    calc
      t ^ 2 = (2 * 3120 ^ 2) * ((t / 3120) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by
        norm_num [Nat.factorial_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTaylor (by norm_num)
  unfold tailWeight
  calc
    t ^ 2 * Real.exp (-t / 78) ≤ (2 * 3120 ^ 2) * Real.exp (t / 3120) * Real.exp (-t / 78) :=
      mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem tailWeight_integrable : IntegrableOn tailWeight (Ioi (50000 : ℝ)) := by
  have expInt := (integrableOn_exp_mul_Ioi (a := -1 / 80) (by norm_num) 50000).const_mul (2 * 3120 ^ 2)
  apply expInt.mono' (show AEStronglyMeasurable tailWeight (_) from
    (show Continuous tailWeight by unfold tailWeight; fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold tailWeight; positivity)]
  exact tailWeight_bound t (by have ht' : 50000 < t := ht; linarith)

private theorem mellinGridMajorant_integrable : IntegrableOn mellinGridMajorant (Ioi (11 : ℝ)) := by
  have expInt := (integrableOn_comp_exp_Ioi tailWeight 11).mpr
    (tailWeight_integrable.mono_set (Ioi_subset_Ioi exp_eleven_gt.le))
  have expanded : IntegrableOn (fun x : ℝ ↦ 2 * 79 ^ 2 * (Real.exp x • tailWeight (Real.exp x)))
      (Ioi (11 : ℝ)) := expInt.const_mul (2 * 79 ^ 2)
  refine expanded.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  unfold mellinGridMajorant tailWeight
  simp only [smul_eq_mul]
  ring

private theorem integral_majorant_twice_lt :
    2 * (∫ x in Ioi (11 : ℝ), mellinGridMajorant x) < 1 / (10 : ℝ) ^ 250 := by
  have majorantIntegral : (∫ x in Ioi (11 : ℝ), mellinGridMajorant x) =
      2 * 79 ^ 2 * ∫ t in Ioi (Real.exp 11), tailWeight t := by
    rw [← integral_comp_exp_Ioi tailWeight 11, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    unfold mellinGridMajorant tailWeight
    simp only [smul_eq_mul]
    ring
  have monoInterval : (∫ t in Ioi (Real.exp 11), tailWeight t) ≤
      ∫ t in Ioi (50000 : ℝ), tailWeight t := by
    apply setIntegral_mono_set tailWeight_integrable
    · exact Eventually.of_forall fun t ↦ by unfold tailWeight; positivity
    · exact Eventually.of_forall (Ioi_subset_Ioi exp_eleven_gt.le)
  have expInt := (integrableOn_exp_mul_Ioi (a := -1 / 80) (by norm_num) 50000).const_mul (2 * 3120 ^ 2)
  have boundIntegral : (∫ t in Ioi (50000 : ℝ), tailWeight t) ≤
      2 * 3120 ^ 2 * (80 * Real.exp (-625)) := by
    calc
      (∫ t in Ioi (50000 : ℝ), tailWeight t) ≤
          ∫ t in Ioi (50000 : ℝ), (2 * 3120 ^ 2) * Real.exp ((-1 / 80 : ℝ) * t) := by
        apply setIntegral_mono_on tailWeight_integrable expInt measurableSet_Ioi
        intro t ht
        exact tailWeight_bound t (by have ht' : 50000 < t := ht; linarith)
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 / 80 : ℝ) < 0)]
        norm_num
        ring
  rw [majorantIntegral]
  have outer (x y : ℝ) (h : x ≤ y) : 2 * (2 * 79 ^ 2 * x) ≤ 2 * (2 * 79 ^ 2 * y) := by
    gcongr
  refine (outer _ _ (monoInterval.trans boundIntegral)).trans_lt ?_
  have expBound : Real.exp (-625) < 1 / (10 : ℝ) ^ 270 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by positivity) exp_tail_gt
  calc
    2 * (2 * 79 ^ 2 * (2 * 3120 ^ 2 * (80 * Real.exp (-625)))) <
        2 * (2 * 79 ^ 2 * (2 * 3120 ^ 2 * (80 * (1 / (10 : ℝ) ^ 270)))) := by gcongr
    _ < 1 / (10 : ℝ) ^ 250 := by
      have coefficients : (2 * (2 * 79 ^ 2 * (2 * 3120 ^ 2 * 80)) : ℝ) < 10 ^ 20 := by norm_num
      calc
        _ = 2 * (2 * 79 ^ 2 * (2 * 3120 ^ 2 * 80)) / (10 : ℝ) ^ 270 := by
          simp only [div_eq_mul_inv, one_mul, mul_assoc]
        _ < 10 ^ 20 / (10 : ℝ) ^ 270 := div_lt_div_of_pos_right coefficients (by positivity)
        _ = _ := by
          rw [show (270 : ℕ) = 20 + 250 by decide, pow_add, div_mul_eq_div_div,
            div_self (by positivity : (10 : ℝ) ^ 20 ≠ 0)]

/-- The weighted error of omitting all grid sites with absolute index greater than 880. -/
theorem mellinGridTruncation_lt {f : ℝ → ℂ} (even : Function.Even f)
    (bound : ∀ x : ℝ, 11 ≤ x → ‖f x‖ ≤ mellinGridMajorant x) :
    ‖(1 / 80 : ℂ) * ((∑' n : ℤ, f ((1 / 80 : ℝ) * n)) -
      (f 0 + 2 * ∑ n ∈ Finset.range 880, f ((1 / 80 : ℝ) * ((n : ℝ) + 1))))‖ <
      1 / (10 : ℝ) ^ 250 := by
  let step : ℝ := 1 / 80
  let H (x : ℝ) := mellinGridMajorant (step * x)
  let G (n : ℕ) := f (step * n)
  let GZ (n : ℤ) := f (step * n)
  have hstep : 0 < step := by norm_num [step]
  have step880 : step * 880 = 11 := by norm_num [step]
  have anti : AntitoneOn H (Ici (880 : ℝ)) := by
    intro x hx y hy hxy
    apply mellinGridMajorant_antitone
    · rw [mem_Ici, ← step880]
      exact mul_le_mul_of_nonneg_left hx hstep.le
    · rw [mem_Ici, ← step880]
      exact mul_le_mul_of_nonneg_left hy hstep.le
    · exact mul_le_mul_of_nonneg_left hxy hstep.le
  have Hint : IntegrableOn H (Ioi (880 : ℝ)) := by
    apply (integrableOn_Ioi_comp_mul_left_iff mellinGridMajorant 880 hstep).mpr
    rw [step880]
    exact mellinGridMajorant_integrable
  have Hnonneg (x : ℝ) (_hx : x ∈ Ioi (880 : ℝ)) : 0 ≤ H x :=
    mellinGridMajorant_nonneg _
  have Hsum : Summable (fun n : ℕ ↦ H n) :=
    anti.summable_of_integrableOn_Ioi (N := 880) Hint Hnonneg
  have Htail : Summable (fun n : ℕ ↦ H (↑(n + 880 + 1 : ℕ))) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff 881).mpr Hsum
  have HtailLe : (∑' n : ℕ, H (↑(n + 880 + 1 : ℕ))) ≤
      80 * ∫ x in Ioi (11 : ℝ), mellinGridMajorant x := by
    refine (anti.tsum_comp_add_le_integral 880 Hint Hnonneg).trans_eq ?_
    change (∫ x in Ioi (880 : ℝ), mellinGridMajorant (step * x)) = _
    rw [integral_comp_mul_left_Ioi _ _ hstep, step880, smul_eq_mul]
    norm_num [step]
  have Gbound (n : ℕ) : ‖G (n + 880 + 1)‖ ≤ H (↑(n + 880 + 1 : ℕ)) := by
    apply bound
    rw [← step880]
    apply mul_le_mul_of_nonneg_left _ hstep.le
    exact_mod_cast (by omega : 880 ≤ n + 880 + 1)
  have Gnorm : Summable (fun n : ℕ ↦ ‖G (n + 880 + 1)‖) :=
    Htail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) Gbound
  have Gsum : Summable G := (summable_nat_add_iff 881).mp (by
    simpa only [Nat.add_assoc] using Gnorm.of_norm)
  have GsumSucc : Summable (fun n : ℕ ↦ G (n + 1)) := (summable_nat_add_iff 1).mpr Gsum
  have evenGrid (n : ℕ) : GZ (-(n + 1)) = G (n + 1) := by
    simp only [GZ, G, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one, mul_neg]
    exact even _
  have lattice : (∑' n : ℤ, GZ n) = f 0 + 2 * ∑' n : ℕ, G (n + 1) := by
    rw [tsum_of_nat_of_neg_add_one Gsum (by simpa only [evenGrid] using GsumSucc)]
    change (∑' n : ℕ, G n) + (∑' n : ℕ, GZ (-(n + 1))) = _
    rw [Gsum.tsum_eq_zero_add]
    simp only [evenGrid, G, Nat.cast_zero, mul_zero]
    ring
  have split :
      (∑' n : ℕ, G (n + 1)) = (∑ n ∈ Finset.range 880, G (n + 1)) +
        ∑' n : ℕ, G (n + 880 + 1) := (GsumSucc.sum_add_tsum_nat_add 880).symm
  have tail : ‖∑' n : ℕ, G (n + 880 + 1)‖ ≤ 80 * ∫ x in Ioi (11 : ℝ), mellinGridMajorant x :=
    (norm_tsum_le_tsum_norm Gnorm).trans ((Gnorm.tsum_le_tsum Gbound Htail).trans HtailLe)
  have diff : ((∑' n : ℤ, GZ n) - (f 0 + 2 * ∑ n ∈ Finset.range 880, G (n + 1))) =
      2 * ∑' n : ℕ, G (n + 880 + 1) := by
    rw [lattice, split]
    ring
  have result :
      ‖(1 / 80 : ℂ) * ((∑' n : ℤ, GZ n) - (f 0 + 2 * ∑ n ∈ Finset.range 880, G (n + 1)))‖ <
        1 / (10 : ℝ) ^ 250 := by
    rw [diff, norm_mul, norm_mul, show ‖(1 / 80 : ℂ)‖ = (1 / 80 : ℝ) by norm_num [norm_div],
      show ‖(2 : ℂ)‖ = (2 : ℝ) by simp, ← mul_assoc]
    calc
      _ ≤ (1 / 80) * 2 * (80 * ∫ x in Ioi (11 : ℝ), mellinGridMajorant x) :=
        mul_le_mul_of_nonneg_left tail (by norm_num)
      _ = 2 * (∫ x in Ioi (11 : ℝ), mellinGridMajorant x) := by ring
      _ < _ := integral_majorant_twice_lt
  simpa only [GZ, G, step, Nat.cast_add, Nat.cast_one] using result

/-- The normalized Fourier expansion satisfies the real-axis majorant used in truncation. -/
theorem norm_secondMellin_real_le {a : ℕ → ℂ} (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    {α : ℝ} (hα : (1 / 78 : ℝ) ≤ α) {x : ℝ} (hx : 0 ≤ x) :
    ‖((x ^ 2 * Real.exp x : ℝ) : ℂ) *
      (∑' n : ℕ, a n * (Real.exp (-α * (n : ℝ) * Real.exp x) : ℂ))‖ ≤ mellinGridMajorant x := by
  let t := Real.exp x
  let q := Real.exp (-t / 78)
  have ht : 1 ≤ t := Real.one_le_exp hx
  have hq : 0 < q := Real.exp_pos _
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  have qLe : q ≤ 78 / 79 := by
    dsimp [q]
    rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have := Real.add_one_le_exp (t / 78)
    linarith
  let term (n : ℕ) := a n * (Real.exp (-α * (n : ℝ) * t) : ℂ)
  have termBound (n : ℕ) : ‖term n‖ ≤ 2 * ((n : ℝ) * q ^ n) := by
    simp only [term, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have exponentBound : -α * (n : ℝ) * t ≤ (n : ℝ) * (-t / 78) := by
      have h := mul_le_mul_of_nonneg_right hα
        (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ t))
      linarith
    rw [← mul_assoc, show q = Real.exp (-t / 78) from rfl, ← Real.exp_nat_mul]
    exact mul_le_mul (ha n) (Real.exp_le_exp.mpr exponentBound) (Real.exp_pos _).le (by positivity)
  have geom := (hasSum_coe_mul_geometric_of_norm_lt_one hq1).summable.mul_left (2 : ℝ)
  have normSum : Summable (fun n : ℕ ↦ ‖term n‖) :=
    geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) termBound
  have series : ‖∑' n : ℕ, term n‖ ≤ 2 * 79 ^ 2 * q := by
    refine (norm_tsum_le_tsum_norm normSum).trans ((normSum.tsum_le_tsum termBound geom).trans ?_)
    rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hq1, ← mul_div_assoc]
    have lower : (1 / 79 : ℝ) ≤ 1 - q := by linarith
    apply (div_le_iff₀ (by positivity : 0 < (1 - q) ^ 2)).mpr
    have sqBound := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 79) lower 2
    have := mul_le_mul_of_nonneg_left sqBound (by positivity : 0 ≤ 2 * 79 ^ 2 * q)
    norm_num at this
    linarith
  have xt : x ≤ t := by linarith [Real.add_one_le_exp x]
  have sq : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx xt 2
  change ‖((x ^ 2 * t : ℝ) : ℂ) * ∑' n : ℕ, term n‖ ≤ _
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    x ^ 2 * t * ‖∑' n : ℕ, term n‖ ≤ t ^ 2 * t * (2 * 79 ^ 2 * q) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right sq (by positivity)) series
        (norm_nonneg _) (by positivity)
    _ = mellinGridMajorant x := by unfold mellinGridMajorant; dsimp [t, q]; ring

end

end LeftToSolve.BSD
