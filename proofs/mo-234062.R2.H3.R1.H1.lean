import OMAReductions.R_mo_234062_R2_H3_R1
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

-- Step mo-234062.R2.H3.R1.H1: hypothesis H1 of reduction mo-234062.R2.H3.R1
-- Credit: @Corcholog

namespace H1Proof

open Real MeasureTheory Filter

/-! ## Section A: Power Series Reduction -/

noncomputable def catCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | n + 2 => (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 4) * catCoeff (n + 1)

lemma catCoeff_zero : catCoeff 0 = 0 := rfl
lemma catCoeff_one : catCoeff 1 = 1 / 2 := rfl

lemma catCoeff_succ_succ (n : ℕ) :
    catCoeff (n + 2) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 4) * catCoeff (n + 1) := rfl

lemma catCoeff_nonneg (n : ℕ) : 0 ≤ catCoeff n := by
  induction n with
  | zero => norm_num [catCoeff]
  | succ n ih =>
    rcases n with _ | n
    · norm_num [catCoeff]
    · rw [catCoeff_succ_succ]
      exact mul_nonneg (by positivity) ih

lemma catCoeff_le_half (n : ℕ) : catCoeff n ≤ 1 / 2 := by
  induction n with
  | zero => norm_num [catCoeff]
  | succ n ih =>
    rcases n with _ | n
    · norm_num [catCoeff]
    · rw [catCoeff_succ_succ]
      have h1 : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 4) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 4) * catCoeff (n + 1)
          ≤ 1 * catCoeff (n + 1) := mul_le_mul_of_nonneg_right h1 (catCoeff_nonneg _)
        _ ≤ 1 / 2 := by linarith

lemma hasSum_one_sub_sqrt (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun n => catCoeff n * y ^ n) (1 - Real.sqrt (1 - y)) := by
  set r : ℝ := (y + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hyr : y < r := by dsimp [r]; linarith
  let g : ℕ → ℝ → ℝ := fun n x => catCoeff (n + 1) * x ^ (n + 1)
  let g' : ℕ → ℝ → ℝ := fun n x => ((n : ℝ) + 1) * catCoeff (n + 1) * x ^ n
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1) * r ^ n
  have hu : Summable u := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1)
    have h0 := summable_geometric_of_lt_one hr0.le hr1
    simpa [u, add_mul, one_mul, pow_one] using h1.add h0
  let S : ℝ → ℝ := fun z => ∑' n, g n z
  have hS_deriv : ∀ x ∈ Set.Ioo (-r) r, HasDerivAt S (∑' n, g' n x) x := by
    intro x hx
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ (y₀ := (0 : ℝ)) ⟨by linarith, hr0⟩ ?_ hx
    · intro n z _
      have hd := hasDerivAt_pow (n + 1) z
      simpa [g, g', mul_assoc, mul_left_comm] using hd.const_mul (catCoeff (n + 1))
    · intro n z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        abs_of_nonneg (catCoeff_nonneg _), abs_pow]
      have hz_le : |z| ≤ r := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      calc ((n : ℝ) + 1) * catCoeff (n + 1) * |z| ^ n
          ≤ ((n : ℝ) + 1) * (1 / 2) * r ^ n := by
            gcongr
            · exact catCoeff_le_half _
      _ ≤ ((n : ℝ) + 1) * r ^ n := by
            have : (0 : ℝ) ≤ ((n : ℝ) + 1) * r ^ n := by positivity
            linarith
    · simp [g]
  have hS_ode : ∀ x ∈ Set.Ioo (-r) r, 2 * (1 - x) * (∑' n, g' n x) + S x = 1 := by
    intro x hx
    have hx_abs : |x| < r := abs_lt.mpr ⟨hx.1, hx.2⟩
    have hx1 : |x| < 1 := lt_trans hx_abs hr1
    have hg'_sum : Summable (fun n => g' n x) := by
      refine Summable.of_norm_bounded hu fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        abs_of_nonneg (catCoeff_nonneg _), abs_pow]
      calc ((n : ℝ) + 1) * catCoeff (n + 1) * |x| ^ n
          ≤ ((n : ℝ) + 1) * (1 / 2) * r ^ n := by gcongr; exact catCoeff_le_half _
        _ ≤ u n := by
            dsimp [u]
            have : (0 : ℝ) ≤ ((n : ℝ) + 1) * r ^ n := by positivity
            linarith
    have hg_sum : Summable (fun n => g n x) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx1) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (catCoeff_nonneg _), abs_pow]
      calc catCoeff (n + 1) * |x| ^ (n + 1) ≤ (1 / 2) * |x| ^ (n + 1) := by gcongr; exact catCoeff_le_half _
        _ ≤ |x| ^ n := by
            rw [pow_succ']
            have : |x| * |x| ^ n ≤ 1 * |x| ^ n := mul_le_mul_of_nonneg_right hx1.le (by positivity)
            linarith [pow_nonneg (abs_nonneg x) n]
    have hsplit : ∑' n, g' n x = g' 0 x + ∑' n, g' (n + 1) x :=
      hg'_sum.tsum_eq_zero_add
    have hshift : 2 * x * (∑' n, g' n x) = ∑' n, (2 * x * g' n x) := by rw [tsum_mul_left]
    have hmul2 : 2 * (∑' n, g' (n + 1) x) = ∑' n, (2 * g' (n + 1) x) := by rw [tsum_mul_left]
    have hS_eq : S x = ∑' n, g n x := rfl
    have h2g0 : 2 * g' 0 x = 1 := by norm_num [g', catCoeff]
    have hsum_term : ∀ n : ℕ, 2 * g' (n + 1) x - 2 * x * g' n x + g n x = 0 := by
      intro n
      simp only [g', g, catCoeff_succ_succ]
      have hne : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    have hsum1 : Summable (fun n => 2 * g' (n + 1) x) :=
      (hg'_sum.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left 2
    have hsum2 : Summable (fun n => 2 * x * g' n x) := hg'_sum.mul_left (2 * x)
    have hcomb := (hsum1.sub hsum2).add hg_sum
    have htsum0 : (∑' n, (2 * g' (n + 1) x - 2 * x * g' n x + g n x)) = 0 := by
      simp_rw [hsum_term, tsum_zero]
    rw [(hsum1.sub hsum2).tsum_add hg_sum, hsum1.tsum_sub hsum2, ← hmul2, ← hshift] at htsum0
    have hlhs : 2 * (1 - x) * (∑' n, g' n x) + S x =
        2 * g' 0 x + (2 * (∑' n, g' (n + 1) x) - 2 * x * (∑' n, g' n x) + ∑' n, g n x) := by
      rw [hsplit, hS_eq]; ring
    rw [hlhs, h2g0, htsum0, add_zero]
  let H : ℝ → ℝ := fun x => (1 - S x) / Real.sqrt (1 - x)
  have hH_deriv : ∀ x ∈ Set.Ioo (-r) r, HasDerivAt H 0 x := by
    intro x hx
    have h1x_pos : 0 < 1 - x := by linarith [hx.2, hr1]
    have hsqrt_ne : Real.sqrt (1 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1x_pos)
    have hd_num : HasDerivAt (fun z => 1 - S z) (-(∑' n, g' n x)) x :=
      (hasDerivAt_const x 1).sub (hS_deriv x hx) |>.congr_deriv (by ring)
    have hd_inner : HasDerivAt (fun z => 1 - z) (-1) x :=
      (hasDerivAt_const x 1).sub (hasDerivAt_id x) |>.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun z => Real.sqrt (1 - z)) (-1 / (2 * Real.sqrt (1 - x))) x :=
      hd_inner.sqrt h1x_pos.ne'
    have hd_div := hd_num.div hd_den hsqrt_ne
    refine hd_div.congr_deriv ?_
    have hode := hS_ode x hx
    have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1x_pos.le
    field_simp [hsqrt_ne]
    rw [hsq]
    linarith [hode]
  have hH_diff : DifferentiableOn ℝ H (Set.Ioo (-r) r) :=
    fun x hx => (hH_deriv x hx).differentiableAt.differentiableWithinAt
  have hH_zero : (Set.Ioo (-r) r).EqOn (deriv H) 0 :=
    fun x hx => (hH_deriv x hx).deriv
  have hH_const := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hH_diff hH_zero
    (x := y) (y := 0) ⟨by linarith, hyr⟩ ⟨by linarith, hr0⟩
  have hH0 : H 0 = 1 := by
    have hS0 : S 0 = 0 := by simp [S, g]
    simp [H, hS0]
  rw [hH0] at hH_const
  have h1y_pos : 0 < 1 - y := by linarith
  have hsqrt_ne : Real.sqrt (1 - y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1y_pos)
  have hSy : S y = 1 - Real.sqrt (1 - y) := by
    have hdiv : (1 - S y) / Real.sqrt (1 - y) = 1 := hH_const
    rw [div_eq_iff hsqrt_ne, one_mul] at hdiv
    linarith
  have hy_abs : |y| < 1 := abs_lt.mpr ⟨by linarith, hy1⟩
  have hg_sum_y : Summable (fun n => g n y) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) hy_abs) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (catCoeff_nonneg _), abs_pow]
    calc catCoeff (n + 1) * |y| ^ (n + 1) ≤ (1 / 2) * |y| ^ (n + 1) := by gcongr; exact catCoeff_le_half _
      _ ≤ |y| ^ n := by
          rw [pow_succ']
          have : |y| * |y| ^ n ≤ 1 * |y| ^ n := mul_le_mul_of_nonneg_right hy_abs.le (by positivity)
          linarith [pow_nonneg (abs_nonneg y) n]
  have hhas : HasSum (fun n => g n y) (1 - Real.sqrt (1 - y)) := by
    rw [← hSy]; exact hg_sum_y.hasSum
  have h0 : catCoeff 0 * y ^ 0 = 0 := by simp [catCoeff]
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one, h0, g, catCoeff_zero] using hhas

lemma summable_mul_of_nonneg {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) := by
  have hf' : Summable (fun n => ‖f n‖) := by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf
  have hg' : Summable (fun n => ‖g n‖) := by simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hg
  exact summable_mul_of_summable_norm hf' hg'

/-! ## Section B: Definitions & Core Identities for Ak, Bk, vk -/

noncomputable def Ak (k : ℕ) (ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k * Real.cos (ξ * t)

noncomputable def Bk (k : ℕ) (ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ k * Real.cos (ξ * t)

noncomputable def vk (k : ℕ) (ξ : ℝ) : ℝ := -Bk k ξ

lemma Ik_eq_Ak_add_vk (k : ℕ) (c ξ : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - c * t) * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) =
      Ak k ξ + c * vk k ξ := by
  have h1 : IntervalIntegrable (fun t => (1 - t ^ 2) ^ k * Real.cos (ξ * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ k * Real.cos (ξ * t)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => c * (t * (1 - t ^ 2) ^ k * Real.cos (ξ * t))) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => c * (t * (1 - t ^ 2) ^ k * Real.cos (ξ * t))).intervalIntegrable 0 1
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - c * t) * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) =
      ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) ^ k * Real.cos (ξ * t) - c * (t * (1 - t ^ 2) ^ k * Real.cos (ξ * t))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  dsimp [Ak, vk, Bk]
  ring

private lemma hasDerivAt_integral_cos_family (w : ℝ → ℝ) (hw : Continuous w) (ξ₀ : ℝ) :
    HasDerivAt (fun ξ => ∫ t in (0 : ℝ)..1, w t * Real.cos (ξ * t))
      (-∫ t in (0 : ℝ)..1, t * w t * Real.sin (ξ₀ * t)) ξ₀ := by
  let F : ℝ → ℝ → ℝ := fun ξ t => w t * Real.cos (ξ * t)
  let F' : ℝ → ℝ → ℝ := fun ξ t => -(t * w t * Real.sin (ξ * t))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hw.abs.continuousOn
    refine ⟨max B 0, fun t ht => le_trans (hB ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := ξ₀) (s := Set.univ)
    (bound := fun _ => max B 0)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun ξ => (by fun_prop : Continuous (F ξ)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F ξ₀)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by fun_prop : Continuous (F' ξ₀)).aestronglyMeasurable
    (by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ξ _ => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      rw [Real.norm_eq_abs]
      dsimp [F']
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ht0]
      calc t * |w t| * |Real.sin (ξ * t)|
          ≤ 1 * (max B 0) * 1 := by
            gcongr
            · exact le_trans (hB t ⟨ht0, ht1⟩) (le_max_left _ _)
            · exact Real.abs_sin_le_one _
        _ = max B 0 := by ring)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      refine Filter.Eventually.of_forall fun t ξ _ => ?_
      have hd : HasDerivAt (fun x => Real.cos (x * t)) (-Real.sin (ξ * t) * t) ξ := by
        simpa using ((hasDerivAt_id ξ).mul_const t).cos
      refine (hd.const_mul (w t)).congr_deriv ?_
      dsimp [F']; ring)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa [F, F', μ, integral_neg] using h.2

private lemma hasDerivAt_integral_sin_family (w : ℝ → ℝ) (hw : Continuous w) (ξ₀ : ℝ) :
    HasDerivAt (fun ξ => ∫ t in (0 : ℝ)..1, w t * Real.sin (ξ * t))
      (∫ t in (0 : ℝ)..1, t * w t * Real.cos (ξ₀ * t)) ξ₀ := by
  let F : ℝ → ℝ → ℝ := fun ξ t => w t * Real.sin (ξ * t)
  let F' : ℝ → ℝ → ℝ := fun ξ t => t * w t * Real.cos (ξ * t)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hw.abs.continuousOn
    refine ⟨max B 0, fun t ht => le_trans (hB ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (x₀ := ξ₀) (s := Set.univ)
    (bound := fun _ => max B 0)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun ξ => (by fun_prop : Continuous (F ξ)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F ξ₀)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (by fun_prop : Continuous (F' ξ₀)).aestronglyMeasurable
    (by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ξ _ => ?_
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      rw [Real.norm_eq_abs]
      dsimp [F']
      rw [abs_mul, abs_mul, abs_of_nonneg ht0]
      calc t * |w t| * |Real.cos (ξ * t)|
          ≤ 1 * (max B 0) * 1 := by
            gcongr
            · exact le_trans (hB t ⟨ht0, ht1⟩) (le_max_left _ _)
            · exact Real.abs_cos_le_one _
        _ = max B 0 := by ring)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      refine Filter.Eventually.of_forall fun t ξ _ => ?_
      have hd : HasDerivAt (fun x => Real.sin (x * t)) (Real.cos (ξ * t) * t) ξ := by
        simpa using ((hasDerivAt_id ξ).mul_const t).sin
      refine (hd.const_mul (w t)).congr_deriv ?_
      dsimp [F']; ring)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa [F, F', μ] using h.2

lemma hasDerivAt_Ak (k : ℕ) (ξ : ℝ) :
    HasDerivAt (Ak k) (-∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) ξ :=
  hasDerivAt_integral_cos_family (fun t => (1 - t ^ 2) ^ k) (by fun_prop) ξ

lemma hasDerivAt_Ak_deriv (k : ℕ) (ξ : ℝ) :
    HasDerivAt (deriv (Ak k)) (-∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) ξ := by
  have hfun : deriv (Ak k) = fun x => -∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ k * Real.sin (x * t) := by
    funext x; exact (hasDerivAt_Ak k x).deriv
  rw [hfun]
  have hd := (hasDerivAt_integral_sin_family (fun t => t * (1 - t ^ 2) ^ k) (by fun_prop) ξ).neg
  refine hd.congr_deriv ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma hasDerivAt_vk (k : ℕ) (ξ : ℝ) :
    HasDerivAt (vk k) (∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) ξ := by
  have hfun : vk k = fun x => -Bk k x := rfl
  rw [hfun]
  have hd := (hasDerivAt_integral_cos_family (fun t => t * (1 - t ^ 2) ^ k) (by fun_prop) ξ).neg
  refine hd.congr_deriv ?_
  rw [neg_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma hasDerivAt_vk_deriv (k : ℕ) (ξ : ℝ) :
    HasDerivAt (deriv (vk k)) (∫ t in (0 : ℝ)..1, t ^ 3 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) ξ := by
  have hfun : deriv (vk k) = fun x => ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (x * t) := by
    funext x; exact (hasDerivAt_vk k x).deriv
  rw [hfun]
  have hd := hasDerivAt_integral_sin_family (fun t => t ^ 2 * (1 - t ^ 2) ^ k) (by fun_prop) ξ
  refine hd.congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

lemma Ak_second_deriv (k : ℕ) (ξ : ℝ) :
    deriv (deriv (Ak k)) ξ + Ak k ξ = Ak (k + 1) ξ := by
  rw [(hasDerivAt_Ak_deriv k ξ).deriv]
  have h1 : IntervalIntegrable (fun t => t ^ 2 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 2 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => (1 - t ^ 2) ^ k * Real.cos (ξ * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ k * Real.cos (ξ * t)).intervalIntegrable 0 1
  dsimp [Ak]
  rw [neg_add_eq_sub, ← intervalIntegral.integral_sub h2 h1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [pow_succ]; ring

lemma vk_second_deriv (k : ℕ) (ξ : ℝ) :
    deriv (deriv (vk k)) ξ + vk k ξ = vk (k + 1) ξ := by
  rw [(hasDerivAt_vk_deriv k ξ).deriv]
  have h1 : IntervalIntegrable (fun t => t ^ 3 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 3 * (1 - t ^ 2) ^ k * Real.cos (ξ * t)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => t * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t * (1 - t ^ 2) ^ k * Real.cos (ξ * t)).intervalIntegrable 0 1
  dsimp [vk, Bk]
  rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [pow_succ]; ring

private lemma hasDerivAt_one_sub_sq_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (1 - x ^ 2) ^ (k + 1)) (-2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k) t := by
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    refine this.congr_deriv ?_; ring
  have hd2 := hd1.pow (k + 1)
  refine hd2.congr_deriv ?_
  push_cast; ring

lemma Ak_succ_mul_eq (k : ℕ) (ξ : ℝ) :
    ξ * Ak (k + 1) ξ = -2 * ((k : ℝ) + 1) * deriv (Ak k) ξ := by
  rw [(hasDerivAt_Ak k ξ).deriv]
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => (1 - t ^ 2) ^ (k + 1))
    (u' := fun t => -2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k)
    (v := fun t => Real.sin (ξ * t))
    (v' := fun t => ξ * Real.cos (ξ * t))
    (fun t _ => hasDerivAt_one_sub_sq_pow k t)
    (fun t _ => by
      have hd := ((hasDerivAt_id t).const_mul ξ).sin
      exact hd.congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => -2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero,
    Real.sin_zero, zero_sub] at h_ibp
  have hlhs : (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * (ξ * Real.cos (ξ * t))) = ξ * Ak (k + 1) ξ := by
    dsimp [Ak]
    rw [show (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * (ξ * Real.cos (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * ((1 - t ^ 2) ^ (k + 1) * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
  have hrhs : (∫ t in (0 : ℝ)..1, (-2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k) * Real.sin (ξ * t)) =
      -2 * ((k : ℝ) + 1) * ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ k * Real.sin (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, (-2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k) * Real.sin (ξ * t)) =
      ∫ t in (0 : ℝ)..1, (-2 * ((k : ℝ) + 1)) * (t * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hlhs, hrhs] at h_ibp
  linarith

lemma Ak_two_step (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    ξ ^ 2 * Ak k ξ = 2 * (k : ℝ) * (2 * (k : ℝ) - 1) * Ak (k - 1) ξ -
      4 * (k : ℝ) * ((k : ℝ) - 1) * Ak (k - 2) ξ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : ξ * Ak (m + 2) ξ = -2 * ((m : ℝ) + 2) * deriv (Ak (m + 1)) ξ := by
    have h1m := Ak_succ_mul_eq (m + 1) ξ
    rw [show m + 2 = m + 1 + 1 from rfl]
    simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using h1m
  have h2 : deriv (fun x => x * Ak (m + 1) x) ξ =
      Ak (m + 1) ξ + ξ * deriv (Ak (m + 1)) ξ := by
    have hd := (hasDerivAt_id ξ).mul (hasDerivAt_Ak (m + 1) ξ).differentiableAt.hasDerivAt
    have hd' : deriv (fun x => x * Ak (m + 1) x) ξ = 1 * Ak (m + 1) ξ + ξ * deriv (Ak (m + 1)) ξ := hd.deriv
    linarith
  have h3 : deriv (fun x => -2 * ((m : ℝ) + 1) * deriv (Ak m) x) ξ =
      -2 * ((m : ℝ) + 1) * deriv (deriv (Ak m)) ξ := by
    have hd := ((hasDerivAt_Ak_deriv m ξ).differentiableAt.hasDerivAt).const_mul (-2 * ((m : ℝ) + 1))
    exact hd.deriv
  have hfun : (fun x => x * Ak (m + 1) x) = fun x => -2 * ((m : ℝ) + 1) * deriv (Ak m) x := by
    funext x; exact Ak_succ_mul_eq m x
  rw [hfun, h3] at h2
  have hode := Ak_second_deriv m ξ
  have heq : ξ * deriv (Ak (m + 1)) ξ = -Ak (m + 1) ξ - 2 * ((m : ℝ) + 1) * (Ak (m + 1) ξ - Ak m ξ) := by
    linear_combination -h2 - 2 * ((m : ℝ) + 1) * hode
  have hmul : ξ ^ 2 * Ak (m + 2) ξ = ξ * (ξ * Ak (m + 2) ξ) := by ring
  rw [hmul, h1]
  have hlin : ξ * (-2 * ((m : ℝ) + 2) * deriv (Ak (m + 1)) ξ) =
      -2 * ((m : ℝ) + 2) * (ξ * deriv (Ak (m + 1)) ξ) := by ring
  rw [hlin, heq]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma vk_ode_step (k : ℕ) (ξ : ℝ) :
    ξ ^ 2 * vk (k + 1) ξ = 1 + 2 * ((k : ℝ) + 1) * vk k ξ - 2 * ((k : ℝ) + 1) * ξ * deriv (vk k) ξ := by
  have h_ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => t * (1 - t ^ 2) ^ (k + 1))
    (u' := fun t => (1 - t ^ 2) ^ (k + 1) - 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k)
    (v := fun t => Real.sin (ξ * t))
    (v' := fun t => ξ * Real.cos (ξ * t))
    (fun t _ => by
      have hd := (hasDerivAt_id t).mul (hasDerivAt_one_sub_sq_pow k t)
      refine hd.congr_deriv ?_; simp [id]; ring)
    (fun t _ => by
      have hd := ((hasDerivAt_id t).const_mul ξ).sin
      exact hd.congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ (k + 1) - 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero,
    Real.sin_zero] at h_ibp1
  have hlhs1 : (∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (k + 1) * (ξ * Real.cos (ξ * t))) = -ξ * vk (k + 1) ξ := by
    dsimp [vk, Bk]
    rw [show (∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (k + 1) * (ξ * Real.cos (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * (t * (1 - t ^ 2) ^ (k + 1) * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hsplit : (∫ t in (0 : ℝ)..1, ((1 - t ^ 2) ^ (k + 1) - 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k) * Real.sin (ξ * t)) =
      (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t)) -
        2 * ((k : ℝ) + 1) * deriv (vk k) ξ := by
    have h1 : IntervalIntegrable (fun t => (1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t => 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)).intervalIntegrable 0 1
    have hcongr : (∫ t in (0 : ℝ)..1, ((1 - t ^ 2) ^ (k + 1) - 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k) * Real.sin (ξ * t)) =
        ∫ t in (0 : ℝ)..1, ((1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t) -
          2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, (hasDerivAt_vk k ξ).deriv]
    congr 1
    rw [show (∫ t in (0 : ℝ)..1, 2 * ((k : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) =
      ∫ t in (0 : ℝ)..1, (2 * ((k : ℝ) + 1)) * (t ^ 2 * (1 - t ^ 2) ^ k * Real.sin (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
  have h_ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => (1 - t ^ 2) ^ (k + 1))
    (u' := fun t => -2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k)
    (v := fun t => -Real.cos (ξ * t))
    (v' := fun t => ξ * Real.sin (ξ * t))
    (fun t _ => hasDerivAt_one_sub_sq_pow k t)
    (fun t _ => by
      have hd := ((hasDerivAt_id t).const_mul ξ).cos.neg
      exact hd.congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => -2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.sin (ξ * t)).intervalIntegrable 0 1)
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero,
    Real.cos_zero, neg_mul, zero_sub] at h_ibp2
  simp_rw [intervalIntegral.integral_neg] at h_ibp2
  have hlhs2 : (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * (ξ * Real.sin (ξ * t))) =
      ξ * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * (ξ * Real.sin (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * ((1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
  have hrhs2 : (∫ t in (0 : ℝ)..1, 2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k * -Real.cos (ξ * t)) =
      2 * ((k : ℝ) + 1) * vk k ξ := by
    dsimp [vk, Bk]
    rw [show (∫ t in (0 : ℝ)..1, 2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k * -Real.cos (ξ * t)) =
      ∫ t in (0 : ℝ)..1, (-2 * ((k : ℝ) + 1)) * (t * (1 - t ^ 2) ^ k * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  have h0s : (1 - (0 : ℝ) ^ 2) ^ (k + 1) = 1 := by simp
  rw [h0s] at h_ibp2
  rw [hlhs2, hrhs2] at h_ibp2
  rw [hlhs1, hsplit] at h_ibp1
  have heq : ξ * (ξ * vk (k + 1) ξ) = ξ * (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (k + 1) * Real.sin (ξ * t)) -
      2 * ((k : ℝ) + 1) * ξ * deriv (vk k) ξ := by
    linear_combination -ξ * h_ibp1
  linear_combination heq + h_ibp2

lemma vk_at_zero (k : ℕ) : vk k 0 = -1 / (2 * ((k : ℝ) + 1)) := by
  dsimp [vk, Bk]
  simp only [zero_mul, Real.cos_zero, mul_one]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -(1 - x ^ 2) ^ (k + 1) / (2 * ((k : ℝ) + 1))) (t * (1 - t ^ 2) ^ k) t := by
    intro t _
    have h := (hasDerivAt_one_sub_sq_pow k t).neg.div_const (2 * ((k : ℝ) + 1))
    refine h.congr_deriv ?_
    have hk0 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    field_simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => t * (1 - t ^ 2) ^ k).intervalIntegrable 0 1)
  rw [hint]
  simp [zero_pow (Nat.succ_ne_zero k)]

lemma vk_two_step (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    ξ ^ 2 * vk k ξ = 1 + 2 * (k : ℝ) * (2 * (k : ℝ) + 1) * vk (k - 1) ξ -
      4 * (k : ℝ) * ((k : ℝ) - 1) * vk (k - 2) ξ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, vk_at_zero (m + 1), vk_at_zero m]
    push_cast
    have h1 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · have h1 := vk_ode_step (m + 1) ξ
    have h2 : deriv (fun x => x ^ 2 * vk (m + 1) x) ξ =
        2 * ξ * vk (m + 1) ξ + ξ ^ 2 * deriv (vk (m + 1)) ξ := by
      have hd := (hasDerivAt_pow 2 ξ).mul (hasDerivAt_vk (m + 1) ξ).differentiableAt.hasDerivAt
      refine hd.deriv.trans ?_; ring
    have h3 : deriv (fun x => 1 + 2 * ((m : ℝ) + 1) * vk m x - 2 * ((m : ℝ) + 1) * x * deriv (vk m) x) ξ =
        2 * ((m : ℝ) + 1) * deriv (vk m) ξ - 2 * ((m : ℝ) + 1) * deriv (vk m) ξ -
          2 * ((m : ℝ) + 1) * ξ * deriv (deriv (vk m)) ξ := by
      have hd1 := (hasDerivAt_const ξ (1 : ℝ)).add (((hasDerivAt_vk m ξ).differentiableAt.hasDerivAt).const_mul (2 * ((m : ℝ) + 1)))
      have hd2 := ((hasDerivAt_id ξ).const_mul (2 * ((m : ℝ) + 1))).mul ((hasDerivAt_vk_deriv m ξ).differentiableAt.hasDerivAt)
      have hd := hd1.sub hd2
      refine hd.deriv.trans ?_; simp
    have hfun : (fun x => x ^ 2 * vk (m + 1) x) =
        fun x => 1 + 2 * ((m : ℝ) + 1) * vk m x - 2 * ((m : ℝ) + 1) * x * deriv (vk m) x := by
      funext x; exact vk_ode_step m x
    rw [hfun, h3] at h2
    have hode := vk_second_deriv m ξ
    have heq : ξ ^ 2 * deriv (vk (m + 1)) ξ =
        -2 * ξ * vk (m + 1) ξ - 2 * ((m : ℝ) + 1) * ξ * (vk (m + 1) ξ - vk m ξ) := by
      linear_combination -h2 - 2 * ((m : ℝ) + 1) * ξ * hode
    have h1' : ξ * (ξ ^ 2 * vk (m + 2) ξ) =
        ξ * (1 + 2 * ((m : ℝ) + 2) * vk (m + 1) ξ) - 2 * ((m : ℝ) + 2) * (ξ ^ 2 * deriv (vk (m + 1)) ξ) := by
      have h1m := h1
      push_cast at h1m ⊢
      linear_combination ξ * h1m
    rw [heq] at h1'
    have hcancel : ξ ^ 2 * vk (m + 2) ξ =
        1 + 2 * ((m : ℝ) + 2) * vk (m + 1) ξ +
          2 * ((m : ℝ) + 2) * (2 * vk (m + 1) ξ + 2 * ((m : ℝ) + 1) * (vk (m + 1) ξ - vk m ξ)) := by
      apply mul_left_cancel₀ hξ0
      linear_combination h1'
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at *
    rw [hcancel]
    push_cast
    ring

lemma Ak_zero (ξ : ℝ) : ξ * Ak 0 ξ = Real.sin ξ := by
  dsimp [Ak]
  simp only [pow_zero, one_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t => Real.sin (ξ * t)) (f' := fun t => ξ * Real.cos (ξ * t))
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).sin.congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mul_one, mul_zero, Real.sin_zero, sub_zero] at h
  exact h

lemma Ak_one (ξ : ℝ) : ξ ^ 3 * Ak 1 ξ = -2 * ξ * Real.cos ξ + 2 * Real.sin ξ := by
  have h1 := Ak_succ_mul_eq 0 ξ
  have h0 : deriv (fun x => x * Ak 0 x) ξ = Ak 0 ξ + ξ * deriv (Ak 0) ξ := by
    have hd := (hasDerivAt_id ξ).mul (hasDerivAt_Ak 0 ξ).differentiableAt.hasDerivAt
    have hd' : deriv (fun x => x * Ak 0 x) ξ = 1 * Ak 0 ξ + ξ * deriv (Ak 0) ξ := hd.deriv
    linarith
  have h0' : (fun x => x * Ak 0 x) = Real.sin := by funext x; exact Ak_zero x
  rw [h0', Real.deriv_sin] at h0
  have hmul : ξ ^ 3 * Ak 1 ξ = ξ ^ 2 * (ξ * Ak 1 ξ) := by ring
  rw [hmul, h1]
  push_cast
  have hlin : ξ ^ 2 * (-2 * (0 + 1) * deriv (Ak 0) ξ) = -2 * ξ * (ξ * deriv (Ak 0) ξ) := by ring
  rw [hlin]
  have hcos : ξ * deriv (Ak 0) ξ = Real.cos ξ - Ak 0 ξ := by linarith
  rw [hcos]
  linear_combination 2 * Ak_zero ξ

lemma vk_zero (ξ : ℝ) : ξ ^ 2 * vk 0 ξ = 1 - Real.cos ξ - ξ * Real.sin ξ := by
  dsimp [vk, Bk]
  simp only [pow_zero, mul_one]
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => t) (u' := fun _ => 1)
    (v := fun t => Real.sin (ξ * t)) (v' := fun t => ξ * Real.cos (ξ * t))
    (fun t _ => hasDerivAt_id t)
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).sin.congr_deriv (by simp; ring))
    (continuous_const.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  simp only [one_mul, mul_one, zero_mul, sub_zero] at h_ibp
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t => -Real.cos (ξ * t)) (f' := fun t => ξ * Real.sin (ξ * t))
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).cos.neg.congr_deriv (by simp; ring))
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.sin (ξ * t)).intervalIntegrable 0 1)
  simp only [mul_one, mul_zero, Real.cos_zero, sub_neg_eq_add] at h2
  have hlhs : (∫ t in (0 : ℝ)..1, t * (ξ * Real.cos (ξ * t))) = ξ * ∫ t in (0 : ℝ)..1, t * Real.cos (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, t * (ξ * Real.cos (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * (t * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring]
    rw [intervalIntegral.integral_const_mul]
  have h2' : (∫ t in (0 : ℝ)..1, ξ * Real.sin (ξ * t)) = ξ * ∫ t in (0 : ℝ)..1, Real.sin (ξ * t) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hlhs] at h_ibp
  rw [h2'] at h2
  linear_combination -ξ * h_ibp + h2

lemma vk_one (ξ : ℝ) :
    ξ ^ 4 * vk 1 ξ = (6 + ξ ^ 2) + (2 * ξ ^ 2 - 6) * Real.cos ξ - 6 * ξ * Real.sin ξ := by
  have h1 := vk_ode_step 0 ξ
  have h0 : deriv (fun x => x ^ 2 * vk 0 x) ξ = 2 * ξ * vk 0 ξ + ξ ^ 2 * deriv (vk 0) ξ := by
    exact ((hasDerivAt_pow 2 ξ).mul (hasDerivAt_vk 0 ξ).differentiableAt.hasDerivAt).deriv.trans (by ring)
  have h0' : (fun x => x ^ 2 * vk 0 x) = fun x => 1 - Real.cos x - x * Real.sin x := by
    funext x; exact vk_zero x
  have hd0 : HasDerivAt (fun x : ℝ => 1 - Real.cos x - x * Real.sin x) (-ξ * Real.cos ξ) ξ := by
    have hd := ((hasDerivAt_const ξ (1 : ℝ)).sub (Real.hasDerivAt_cos ξ)).sub
      ((hasDerivAt_id ξ).mul (Real.hasDerivAt_sin ξ))
    refine hd.congr_deriv ?_; simp
  rw [h0', hd0.deriv] at h0
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  · apply mul_left_cancel₀ hξ0
    have hmul : ξ * (ξ ^ 4 * vk 1 ξ) = ξ ^ 3 * (ξ ^ 2 * vk 1 ξ) := by ring
    rw [hmul, h1]
    push_cast
    have heq : ξ ^ 3 * (1 + 2 * (0 + 1) * vk 0 ξ - 2 * (0 + 1) * ξ * deriv (vk 0) ξ) =
        ξ ^ 3 + 2 * ξ * (ξ ^ 2 * vk 0 ξ) - 2 * ξ ^ 2 * (ξ ^ 2 * deriv (vk 0) ξ) := by ring
    rw [heq]
    have hdv : ξ ^ 2 * deriv (vk 0) ξ = -ξ * Real.cos ξ - 2 * ξ * vk 0 ξ := by linarith
    rw [hdv]
    linear_combination (6 * ξ) * vk_zero ξ

noncomputable def yk (k : ℕ) (ξ : ℝ) : ℝ := ξ ^ (k + 1) * Ak k ξ
noncomputable def zk (k : ℕ) (ξ : ℝ) : ℝ := ξ ^ (k + 1) * vk k ξ

lemma hasDerivAt_yk (k : ℕ) (ξ : ℝ) :
    HasDerivAt (yk k) (((k : ℝ) + 1) * ξ ^ k * Ak k ξ + ξ ^ (k + 1) * deriv (Ak k) ξ) ξ := by
  have hd := (hasDerivAt_pow (k + 1) ξ).mul (hasDerivAt_Ak k ξ).differentiableAt.hasDerivAt
  refine hd.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_yk_deriv (k : ℕ) (ξ : ℝ) :
    HasDerivAt (deriv (yk k))
      (((k : ℝ) + 1) * (k : ℝ) * ξ ^ (k - 1) * Ak k ξ +
        2 * ((k : ℝ) + 1) * ξ ^ k * deriv (Ak k) ξ +
        ξ ^ (k + 1) * deriv (deriv (Ak k)) ξ) ξ := by
  have hfun : deriv (yk k) = fun x => ((k : ℝ) + 1) * x ^ k * Ak k x + x ^ (k + 1) * deriv (Ak k) x := by
    funext x; exact (hasDerivAt_yk k x).deriv
  rw [hfun]
  have hd1 := ((hasDerivAt_pow k ξ).const_mul ((k : ℝ) + 1)).mul (hasDerivAt_Ak k ξ).differentiableAt.hasDerivAt
  have hd2 := (hasDerivAt_pow (k + 1) ξ).mul (hasDerivAt_Ak_deriv k ξ).differentiableAt.hasDerivAt
  refine (hd1.add hd2).congr_deriv ?_
  rcases k with _ | k
  · simp; ring
  · push_cast; ring

lemma yk_second_deriv (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (deriv (yk k)) ξ = ((k : ℝ) * ((k : ℝ) + 1) / ξ ^ 2 - 1) * yk k ξ := by
  rw [(hasDerivAt_yk_deriv k ξ).deriv]
  have h1 := Ak_succ_mul_eq k ξ
  have h2 := Ak_second_deriv k ξ
  have hdd : deriv (deriv (Ak k)) ξ = -2 * ((k : ℝ) + 1) / ξ * deriv (Ak k) ξ - Ak k ξ := by
    have h3 : ξ * (deriv (deriv (Ak k)) ξ + Ak k ξ) = -2 * ((k : ℝ) + 1) * deriv (Ak k) ξ := by
      rw [h2]; exact h1
    apply mul_left_cancel₀ hξ
    field_simp [hξ]
    linarith
  rw [hdd]
  dsimp [yk]
  rcases k with _ | k
  · simp; field_simp [hξ]; ring
  · simp only [Nat.add_sub_cancel]
    rw [pow_succ' ξ (k + 1), pow_succ' ξ k]
    push_cast
    field_simp [hξ]
    ring

lemma yk_deriv_eq (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (yk k) ξ = ((k : ℝ) + 1) / ξ * yk k ξ - 1 / (2 * ((k : ℝ) + 1)) * yk (k + 1) ξ := by
  rw [(hasDerivAt_yk k ξ).deriv]
  have h1 := Ak_succ_mul_eq k ξ
  have hk0 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hda : deriv (Ak k) ξ = -(ξ * Ak (k + 1) ξ) / (2 * ((k : ℝ) + 1)) := by
    apply mul_left_cancel₀ hk0
    rw [mul_div_cancel₀ _ hk0]
    linarith
  rw [hda]
  dsimp [yk]
  rw [pow_succ' ξ (k + 1), pow_succ' ξ k]
  field_simp [hξ, hk0]
  ring

lemma hasDerivAt_zk (k : ℕ) (ξ : ℝ) :
    HasDerivAt (zk k) (((k : ℝ) + 1) * ξ ^ k * vk k ξ + ξ ^ (k + 1) * deriv (vk k) ξ) ξ := by
  have hd := (hasDerivAt_pow (k + 1) ξ).mul (hasDerivAt_vk k ξ).differentiableAt.hasDerivAt
  refine hd.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_zk_deriv (k : ℕ) (ξ : ℝ) :
    HasDerivAt (deriv (zk k))
      (((k : ℝ) + 1) * (k : ℝ) * ξ ^ (k - 1) * vk k ξ +
        2 * ((k : ℝ) + 1) * ξ ^ k * deriv (vk k) ξ +
        ξ ^ (k + 1) * deriv (deriv (vk k)) ξ) ξ := by
  have hfun : deriv (zk k) = fun x => ((k : ℝ) + 1) * x ^ k * vk k x + x ^ (k + 1) * deriv (vk k) x := by
    funext x; exact (hasDerivAt_zk k x).deriv
  rw [hfun]
  have hd1 := ((hasDerivAt_pow k ξ).const_mul ((k : ℝ) + 1)).mul (hasDerivAt_vk k ξ).differentiableAt.hasDerivAt
  have hd2 := (hasDerivAt_pow (k + 1) ξ).mul (hasDerivAt_vk_deriv k ξ).differentiableAt.hasDerivAt
  refine (hd1.add hd2).congr_deriv ?_
  rcases k with _ | k
  · simp; ring
  · push_cast; ring

lemma zk_second_deriv (k : ℕ) (hk : 1 ≤ k) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (deriv (zk k)) ξ = ξ ^ (k - 1) + (((k : ℝ) + 1) * ((k : ℝ) + 2) / ξ ^ 2 - 1) * zk k ξ := by
  rw [(hasDerivAt_zk_deriv k ξ).deriv]
  have h1 := vk_ode_step k ξ
  have h2 := vk_second_deriv k ξ
  rw [← h2] at h1
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have hdd : deriv (deriv (vk k)) ξ =
      (1 + 2 * ((k : ℝ) + 1) * vk k ξ - 2 * ((k : ℝ) + 1) * ξ * deriv (vk k) ξ) / ξ ^ 2 - vk k ξ := by
    apply mul_left_cancel₀ hξ2
    rw [mul_sub, mul_div_cancel₀ _ hξ2]
    linarith
  rw [hdd]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  dsimp [zk]
  rw [pow_succ' ξ (m + 1), pow_succ' ξ m]
  push_cast
  field_simp [hξ]
  ring

/-! ## Section C: Regime 1 (Alternating Series for 0 ≤ ξ ≤ √(4k+6)) -/

noncomputable def αk (k n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, t ^ (2 * n) * (1 - t ^ 2) ^ k) / ((2 * n).factorial : ℝ)

noncomputable def βk (k n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, t ^ (2 * n + 1) * (1 - t ^ 2) ^ k) / ((2 * n).factorial : ℝ)

noncomputable def γk (k : ℕ) (c : ℝ) (n : ℕ) : ℝ := αk k n - c * βk k n

lemma αk_nonneg (k n : ℕ) : 0 ≤ αk k n := by
  dsimp [αk]
  apply div_nonneg
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by nlinarith [ht.1, ht.2]) _)
  · positivity

lemma βk_nonneg (k n : ℕ) : 0 ≤ βk k n := by
  dsimp [βk]
  apply div_nonneg
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by nlinarith [ht.1, ht.2]) _)
  · positivity

lemma βk_zero (k : ℕ) : βk k 0 = 1 / (2 * ((k : ℝ) + 1)) := by
  dsimp [βk]
  simp only [pow_one, Nat.cast_one, div_one]
  have h := vk_at_zero k
  dsimp [vk, Bk] at h
  simp only [zero_mul, Real.cos_zero, mul_one] at h
  have h1 : (∫ t in (0 : ℝ)..1, t ^ (2 * 0 + 1) * (1 - t ^ 2) ^ k) = ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ k := by
    refine intervalIntegral.integral_congr fun t _ => ?_; simp
  rw [neg_div] at h
  linarith

lemma γk_nonneg (k : ℕ) {c : ℝ} (hc1 : c ≤ 1) (n : ℕ) : 0 ≤ γk k c n := by
  dsimp [γk, αk, βk]
  rw [← mul_div_assoc, ← sub_div]
  apply div_nonneg _ (by positivity)
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (2 * n) * (1 - t ^ 2) ^ k) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => t ^ (2 * n) * (1 - t ^ 2) ^ k).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => c * (t ^ (2 * n + 1) * (1 - t ^ 2) ^ k)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => c * (t ^ (2 * n + 1) * (1 - t ^ 2) ^ k)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  have heq : t ^ (2 * n) * (1 - t ^ 2) ^ k - c * (t ^ (2 * n + 1) * (1 - t ^ 2) ^ k) =
      (1 - c * t) * t ^ (2 * n) * (1 - t ^ 2) ^ k := by rw [pow_succ]; ring
  rw [heq]
  have hct : 0 ≤ 1 - c * t := by nlinarith [ht.1, ht.2]
  exact mul_nonneg (mul_nonneg hct (pow_nonneg ht.1 _)) (pow_nonneg (by nlinarith [ht.1, ht.2]) _)

private lemma moment_step (k m : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ (m + 2) * (1 - t ^ 2) ^ k) =
      ((m : ℝ) + 1) / ((m : ℝ) + 2 * (k : ℝ) + 3) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t ^ 2) ^ k := by
  have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun t => t ^ (m + 1))
    (u' := fun t => ((m : ℝ) + 1) * t ^ m)
    (v := fun t => -(1 - t ^ 2) ^ (k + 1) / (2 * ((k : ℝ) + 1)))
    (v' := fun t => t * (1 - t ^ 2) ^ k)
    (fun t _ => by simpa [Nat.cast_add] using hasDerivAt_pow (m + 1) t)
    (fun t _ => by
      have hd := (hasDerivAt_one_sub_sq_pow k t).neg.div_const (2 * ((k : ℝ) + 1))
      refine hd.congr_deriv ?_
      have hk0 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp)
    ((by fun_prop : Continuous fun t : ℝ => ((m : ℝ) + 1) * t ^ m).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => t * (1 - t ^ 2) ^ k).intervalIntegrable 0 1)
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero m),
    neg_zero, zero_div, mul_zero, zero_mul, sub_zero, zero_sub] at h_ibp
  have hlhs : (∫ t in (0 : ℝ)..1, t ^ (m + 1) * (t * (1 - t ^ 2) ^ k)) =
      ∫ t in (0 : ℝ)..1, t ^ (m + 2) * (1 - t ^ 2) ^ k := by
    refine intervalIntegral.integral_congr fun t _ => ?_; rw [pow_succ, pow_succ]; ring
  have hrhs : (∫ t in (0 : ℝ)..1, ((m : ℝ) + 1) * t ^ m * (-(1 - t ^ 2) ^ (k + 1) / (2 * ((k : ℝ) + 1)))) =
      -((m : ℝ) + 1) / (2 * ((k : ℝ) + 1)) *
        ((∫ t in (0 : ℝ)..1, t ^ m * (1 - t ^ 2) ^ k) - ∫ t in (0 : ℝ)..1, t ^ (m + 2) * (1 - t ^ 2) ^ k) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ m * (1 - t ^ 2) ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => t ^ m * (1 - t ^ 2) ^ k).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ (m + 2) * (1 - t ^ 2) ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => t ^ (m + 2) * (1 - t ^ 2) ^ k).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [pow_succ (1 - t ^ 2) k, pow_succ t (m + 1), pow_succ t m]
    ring
  rw [hlhs, hrhs] at h_ibp
  have hk0 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hd0 : ((m : ℝ) + 2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp at h_ibp ⊢
  linarith

lemma αk_succ (k n : ℕ) :
    αk k (n + 1) = αk k n / (4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2)) := by
  dsimp [αk]
  have hm := moment_step k (2 * n)
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, hm]
  have hfac : ((2 * n + 2).factorial : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hfac]
  push_cast
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h4 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : (4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2)) ≠ 0 := by positivity
  field_simp
  ring

lemma βk_succ (k n : ℕ) :
    βk k (n + 1) = βk k n / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2)) := by
  dsimp [βk]
  have hm := moment_step k (2 * n + 1)
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, hm]
  have hfac : ((2 * (n + 1)).factorial : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hfac]
  push_cast
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (n : ℝ) + 1 + 2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h4 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2)) ≠ 0 := by positivity
  field_simp
  ring

lemma γk_succ_le (k : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    γk k c (n + 1) ≤ γk k c n / (4 * (k : ℝ) + 6) := by
  have hα := αk_succ k n
  have hβ := βk_succ k n
  have hD1 : 0 < 4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2) := by positivity
  have hD2 : 0 < 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2) := by positivity
  have hDle : 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2) ≤
      4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2) := by nlinarith
  have hβ_ge : βk k n / (4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2)) ≤ βk k (n + 1) := by
    rw [hβ]
    exact div_le_div_of_nonneg_left (βk_nonneg k n) hD2 hDle
  have hstep1 : γk k c (n + 1) ≤ γk k c n / (4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2)) := by
    dsimp [γk]
    rw [hα, sub_div]
    have hmul : c * (βk k n / (4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2))) ≤ c * βk k (n + 1) :=
      mul_le_mul_of_nonneg_left hβ_ge hc0
    rw [← mul_div_assoc] at hmul
    linarith
  have hD_ge : 4 * (k : ℝ) + 6 ≤ 4 * ((n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 3 / 2) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  exact le_trans hstep1 (div_le_div_of_nonneg_left (γk_nonneg k hc1 n) (by positivity) hD_ge)

private lemma hasSum_integral_cos_series (w : ℝ → ℝ) (hw : Continuous w) (ξ : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * ((∫ t in (0 : ℝ)..1, t ^ (2 * n) * w t) / ((2 * n).factorial : ℝ)) * ξ ^ (2 * n))
      (∫ t in (0 : ℝ)..1, w t * Real.cos (ξ * t)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hw.abs.continuousOn
    refine ⟨max B 0, fun t ht => le_trans (hB ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hsum_bound : Summable (fun n : ℕ => M * |ξ| ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    have hexp := Real.summable_pow_div_factorial |ξ|
    have heven : Summable (fun n : ℕ => |ξ| ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
      hexp.comp_injective (fun a b h => by omega)
    simpa [mul_div_assoc] using heven.mul_left M
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun n t => w t * ((-1 : ℝ) ^ n * (ξ * t) ^ (2 * n) / ((2 * n).factorial : ℝ)))
    (f := fun t => w t * Real.cos (ξ * t))
    (bound := fun n _ => M * |ξ| ^ (2 * n) / ((2 * n).factorial : ℝ))
    (fun n => (by fun_prop : Continuous fun t : ℝ => w t * ((-1 : ℝ) ^ n * (ξ * t) ^ (2 * n) / ((2 * n).factorial : ℝ))).aestronglyMeasurable)
    (by
      intro n
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul, abs_of_nonneg ht.1.le, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * n).factorial : ℝ))]
      have ht1 : t ^ (2 * n) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have hwt : |w t| ≤ M := le_trans (hB t ⟨ht.1.le, ht.2⟩) (le_max_left _ _)
      rw [mul_pow, ← mul_div_assoc]
      have h1 : |ξ| ^ (2 * n) * t ^ (2 * n) ≤ |ξ| ^ (2 * n) := mul_le_of_le_one_right (by positivity) ht1
      gcongr
      exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _))
    (by filter_upwards with t _; exact hsum_bound)
    (continuous_const.intervalIntegrable 0 1)
    (by
      filter_upwards with t _
      exact (Real.hasSum_cos (ξ * t)).mul_left (w t))
  refine hswap.congr_fun fun n => ?_
  have heq : (∫ t in (0 : ℝ)..1, w t * ((-1 : ℝ) ^ n * (ξ * t) ^ (2 * n) / ((2 * n).factorial : ℝ))) =
      ∫ t in (0 : ℝ)..1, ((-1 : ℝ) ^ n * ξ ^ (2 * n) / ((2 * n).factorial : ℝ)) * (t ^ (2 * n) * w t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_pow]; ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

lemma hasSum_Ak (k : ℕ) (ξ : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * αk k n * ξ ^ (2 * n)) (Ak k ξ) :=
  hasSum_integral_cos_series (fun t => (1 - t ^ 2) ^ k) (by fun_prop) ξ

lemma hasSum_Bk (k : ℕ) (ξ : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * βk k n * ξ ^ (2 * n)) (Bk k ξ) := by
  have h := hasSum_integral_cos_series (fun t => t * (1 - t ^ 2) ^ k) (by fun_prop) ξ
  refine h.congr_fun fun n => ?_
  dsimp [βk]
  have heq : (∫ t in (0 : ℝ)..1, t ^ (2 * n) * (t * (1 - t ^ 2) ^ k)) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * n + 1) * (1 - t ^ 2) ^ k := by
    refine intervalIntegral.integral_congr fun t _ => ?_; rw [pow_succ]; ring
  rw [heq]

lemma alternating_hasSum_nonneg {u : ℕ → ℝ} {S : ℝ}
    (hsum : HasSum (fun n => (-1 : ℝ) ^ n * u n) S)
    (hu_dec : ∀ n, u (n + 1) ≤ u n) : 0 ≤ S := by
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n * u n) atTop (nhds S) :=
    hsum.tendsto_sum_nat.comp h2N
  have hev : ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n * u n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1, h2]
      linarith [hu_dec (2 * N)]
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hev

lemma alternating_hasSum_le_partial {u : ℕ → ℝ} {S : ℝ} (m : ℕ)
    (hsum : HasSum (fun n => (-1 : ℝ) ^ n * u n) S)
    (hu_dec : ∀ n, 2 * m + 1 ≤ n → u (n + 1) ≤ u n) :
    S ≤ ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * u i := by
  have h2N : Tendsto (fun N : ℕ => 2 * m + 1 + 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩)
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * m + 1 + 2 * N), (-1 : ℝ) ^ n * u n) atTop (nhds S) :=
    hsum.tendsto_sum_nat.comp h2N
  have hev : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * m + 1 + 2 * N), (-1 : ℝ) ^ n * u n ≤
      ∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * u i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * m + 1 + 2 * (N + 1) = (2 * m + 1 + 2 * N) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m + 1 + 2 * N) = -1 := by
        rw [show 2 * m + 1 + 2 * N = 2 * (m + N) + 1 by omega, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * m + 1 + 2 * N + 1) = 1 := by
        rw [pow_succ, h1]; ring
      rw [h1, h2]
      linarith [hu_dec (2 * m + 1 + 2 * N) (by omega)]
  exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds hev

lemma regime1_nonneg (k : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ξ : ℝ) (hξ : ξ ^ 2 ≤ 4 * (k : ℝ) + 6) :
    0 ≤ Ak k ξ + c * vk k ξ := by
  have hsum : HasSum (fun n => (-1 : ℝ) ^ n * (γk k c n * ξ ^ (2 * n))) (Ak k ξ + c * vk k ξ) := by
    have h1 := hasSum_Ak k ξ
    have h2 := (hasSum_Bk k ξ).mul_left c
    have h3 := h1.sub h2
    dsimp [vk]
    rw [mul_neg, ← sub_eq_add_neg]
    refine h3.congr_fun fun n => ?_
    dsimp [γk]; ring
  refine alternating_hasSum_nonneg hsum fun n => ?_
  have hstep := γk_succ_le k hc0 hc1 n
  have h4k : (0 : ℝ) < 4 * (k : ℝ) + 6 := by positivity
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  calc γk k c (n + 1) * (ξ ^ (2 * n) * ξ ^ 2)
      ≤ (γk k c n / (4 * (k : ℝ) + 6)) * (ξ ^ (2 * n) * (4 * (k : ℝ) + 6)) := by
        have hξn : 0 ≤ ξ ^ (2 * n) := by rw [pow_mul]; positivity
        have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
        have hmul1 : γk k c (n + 1) * (ξ ^ (2 * n) * ξ ^ 2) ≤
            (γk k c n / (4 * (k : ℝ) + 6)) * (ξ ^ (2 * n) * ξ ^ 2) :=
          mul_le_mul_of_nonneg_right hstep (mul_nonneg hξn hξ2)
        have hmul2 : (γk k c n / (4 * (k : ℝ) + 6)) * (ξ ^ (2 * n) * ξ ^ 2) ≤
            (γk k c n / (4 * (k : ℝ) + 6)) * (ξ ^ (2 * n) * (4 * (k : ℝ) + 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hξn) (div_nonneg (γk_nonneg k hc1 n) h4k.le)
        exact le_trans hmul1 hmul2
    _ = γk k c n * ξ ^ (2 * n) := by field_simp

/-! ## Section D: Regime 2 (Bessel ODE & Wronskian Positivity for k ≥ 3) -/

lemma vk_at_xi0_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < vk k (Real.sqrt (4 * (k : ℝ) + 6)) := by
  set ξ0 : ℝ := Real.sqrt (4 * (k : ℝ) + 6)
  have hξ0_sq : ξ0 ^ 2 = 4 * (k : ℝ) + 6 := Real.sq_sqrt (by positivity)
  have hsum : HasSum (fun n => (-1 : ℝ) ^ n * (βk k n * (4 * (k : ℝ) + 6) ^ n)) (Bk k ξ0) := by
    refine (hasSum_Bk k ξ0).congr_fun fun n => ?_
    rw [pow_mul, hξ0_sq]; ring
  have hle := alternating_hasSum_le_partial 2 hsum (by
    intro n hn
    rw [βk_succ k n, pow_succ]
    have hD : 0 < 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2) := by positivity
    have hle_den : 4 * (k : ℝ) + 6 ≤ 2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2) := by
      have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hrat : (4 * (k : ℝ) + 6) / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one hD]; exact hle_den
    calc βk k n / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2)) * ((4 * (k : ℝ) + 6) ^ n * (4 * (k : ℝ) + 6))
        = βk k n * (4 * (k : ℝ) + 6) ^ n * ((4 * (k : ℝ) + 6) / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2))) := by ring
      _ ≤ βk k n * (4 * (k : ℝ) + 6) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hrat (mul_nonneg (βk_nonneg k n) (by positivity))
      _ = βk k n * (4 * (k : ℝ) + 6) ^ n := by ring)
  have hb0 : 0 < βk k 0 := by rw [βk_zero]; positivity
  have hb1 : βk k 1 = βk k 0 / (2 * ((k : ℝ) + 2)) := by
    have := βk_succ k 0; norm_num at this; simpa [add_comm, add_left_comm] using this
  have hb2 : βk k 2 = βk k 1 / (6 * ((k : ℝ) + 3)) := by
    have := βk_succ k 1; norm_num at this; ring_nf at this ⊢; linarith
  have hb3 : βk k 3 = βk k 2 / (10 * ((k : ℝ) + 4)) := by
    have := βk_succ k 2; norm_num at this; ring_nf at this ⊢; linarith
  have hb4 : βk k 4 = βk k 3 / (14 * ((k : ℝ) + 5)) := by
    have := βk_succ k 3; norm_num at this; ring_nf at this ⊢; linarith
  have hsum5 : (∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * (βk k i * (4 * (k : ℝ) + 6) ^ i)) =
      βk k 0 * (-136416 - 101808 * ((k : ℝ) - 2) - 25088 * ((k : ℝ) - 2) ^ 2 -
        2576 * ((k : ℝ) - 2) ^ 3 - 80 * ((k : ℝ) - 2) ^ 4) /
        (1680 * ((k : ℝ) + 2) * ((k : ℝ) + 3) * ((k : ℝ) + 4) * ((k : ℝ) + 5)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hb4, hb3, hb2, hb1]
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
    have h5 : (k : ℝ) + 5 ≠ 0 := by positivity
    field_simp
    ring
  have hneg : ∑ i ∈ Finset.range 5, (-1 : ℝ) ^ i * (βk k i * (4 * (k : ℝ) + 6) ^ i) < 0 := by
    rw [hsum5]
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply mul_neg_of_pos_of_neg hb0
    have hj : (0 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hj2 : (0 : ℝ) ≤ ((k : ℝ) - 2) ^ 2 := sq_nonneg _
    have hj3 : (0 : ℝ) ≤ ((k : ℝ) - 2) ^ 3 := pow_nonneg hj 3
    have hj4 : (0 : ℝ) ≤ ((k : ℝ) - 2) ^ 4 := pow_nonneg hj 4
    linarith
  have hBk_neg : Bk k ξ0 < 0 := lt_of_le_of_lt hle hneg
  dsimp [vk]
  linarith

private lemma ode_pos_on_convex_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hf'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hf'_cont : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 < f a) (hf'a : 0 < deriv f a)
    (hode : ∀ x ∈ Set.Icc a b, 0 < f x → 0 ≤ deriv (deriv f) x) :
    ∀ x ∈ Set.Icc a b, 0 < f x ∧ 0 < deriv f x := by
  have hf'_pos : ∀ x ∈ Set.Icc a b, 0 < deriv f x := by
    by_contra hnot
    push_neg at hnot
    let S : Set ℝ := {x ∈ Set.Icc a b | deriv f x ≤ 0}
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨x, hx, hxle⟩; exact ⟨x, hx, hxle⟩
    have hS_bdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Set.Icc a b) := isClosed_Icc
      have h2 := hf'_cont.preimage_isClosed_of_isClosed h1 (isClosed_Iic (a := (0 : ℝ)))
      exact h2
    set xm : ℝ := sInf S
    have hxm_mem : xm ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hxm_gt : a < xm := by
      rcases lt_or_eq_of_le hxm_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso; rw [← heq] at hxm_mem; linarith [hxm_mem.2]
    have hlt_pos : ∀ x ∈ Set.Ico a xm, 0 < deriv f x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hxS : x ∈ S := ⟨⟨hx.1, le_trans hx.2.le hxm_mem.1.2⟩, hle⟩
      exact not_lt.mpr (csInf_le hS_bdd hxS) hx.2
    have hf_mono : MonotoneOn f (Set.Icc a xm) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a xm)
      · exact fun x hx => (hf_diff x ⟨hx.1, le_trans hx.2 hxm_mem.1.2⟩).continuousAt.continuousWithinAt
      · exact fun x hx => (hf_diff x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hxm_mem.1.2⟩).differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        have hxlt : x < xm := by
          have hy : x + ε / 2 ∈ Set.Icc a xm := hsub (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
            linarith)
          linarith [hy.2]
        exact (hlt_pos x ⟨hxi.1, hxlt⟩).le
    have hf_pos_on : ∀ x ∈ Set.Icc a xm, 0 < f x := fun x hx =>
      lt_of_lt_of_le hfa (hf_mono ⟨le_rfl, hxm_gt.le⟩ hx hx.1)
    have hf'_mono : MonotoneOn (deriv f) (Set.Icc a xm) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a xm)
      · exact hf'_cont.mono (Set.Icc_subset_Icc_right hxm_mem.1.2)
      · exact fun x hx => (hf'_diff x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hxm_mem.1.2⟩).differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        exact hode x ⟨hxi.1, le_trans hxi.2 hxm_mem.1.2⟩ (hf_pos_on x hxi)
    have hge : deriv f a ≤ deriv f xm := hf'_mono ⟨le_rfl, hxm_gt.le⟩ ⟨hxm_gt.le, le_rfl⟩ hxm_gt.le
    linarith [hxm_mem.2]
  have hf_mono_all : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hf_diff x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_diff x (interior_subset hx)).differentiableWithinAt
    · intro x hx; exact (hf'_pos x (interior_subset hx)).le
  intro x hx
  exact ⟨lt_of_lt_of_le hfa (hf_mono_all ⟨le_rfl, hab⟩ hx hx.1), hf'_pos x hx⟩

private lemma wronskian_pos_on_Icc {f : ℝ → ℝ} {a : ℝ}
    (hf_diff : ∀ x ∈ Set.Icc a (a + 3 / 2), DifferentiableAt ℝ f x)
    (hf'_diff : ∀ x ∈ Set.Icc a (a + 3 / 2), DifferentiableAt ℝ (deriv f) x)
    (hf'_cont : ContinuousOn (deriv f) (Set.Icc a (a + 3 / 2)))
    (hfa : 0 < f a) (hf'a : 0 < deriv f a)
    (hode : ∀ x ∈ Set.Icc a (a + 3 / 2), 0 < f x → 0 ≤ deriv (deriv f) x + f x) :
    ∀ x ∈ Set.Icc a (a + 3 / 2), 0 < f x := by
  have hcos_pos : ∀ x ∈ Set.Icc a (a + 3 / 2), 0 < Real.cos (x - a) := by
    intro x hx
    apply Real.cos_pos_of_mem_Ioo
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    constructor <;> linarith [hx.1, hx.2]
  let W : ℝ → ℝ := fun x => deriv f x * Real.cos (x - a) + f x * Real.sin (x - a)
  let q : ℝ → ℝ := fun x => f x / Real.cos (x - a)
  have hW_deriv : ∀ x ∈ Set.Icc a (a + 3 / 2),
      HasDerivAt W ((deriv (deriv f) x + f x) * Real.cos (x - a)) x := by
    intro x hx
    have hsub : HasDerivAt (fun t => t - a) 1 x := (hasDerivAt_id x).sub_const a
    have hcos : HasDerivAt (fun t => Real.cos (t - a)) (-Real.sin (x - a)) x := by
      simpa using hsub.cos
    have hsin : HasDerivAt (fun t => Real.sin (t - a)) (Real.cos (x - a)) x := by
      simpa using hsub.sin
    have hd1 := (hf'_diff x hx).hasDerivAt.mul hcos
    have hd2 := (hf_diff x hx).hasDerivAt.mul hsin
    refine (hd1.add hd2).congr_deriv ?_; ring
  have hq_deriv : ∀ x ∈ Set.Icc a (a + 3 / 2),
      HasDerivAt q (W x / Real.cos (x - a) ^ 2) x := by
    intro x hx
    have hsub : HasDerivAt (fun t => t - a) 1 x := (hasDerivAt_id x).sub_const a
    have hcos : HasDerivAt (fun t => Real.cos (t - a)) (-Real.sin (x - a)) x := by
      simpa using hsub.cos
    have hd := (hf_diff x hx).hasDerivAt.div hcos (ne_of_gt (hcos_pos x hx))
    refine hd.congr_deriv ?_; dsimp [W]; ring
  have hW_cont : ContinuousOn W (Set.Icc a (a + 3 / 2)) := by
    have hf_cont : ContinuousOn f (Set.Icc a (a + 3 / 2)) :=
      fun x hx => (hf_diff x hx).continuousAt.continuousWithinAt
    exact (hf'_cont.mul (by fun_prop : Continuous fun x => Real.cos (x - a)).continuousOn).add
      (hf_cont.mul (by fun_prop : Continuous fun x => Real.sin (x - a)).continuousOn)
  have hWa : 0 < W a := by simp [W, hf'a]
  have hW_pos : ∀ x ∈ Set.Icc a (a + 3 / 2), 0 < W x := by
    by_contra hnot
    push_neg at hnot
    let S : Set ℝ := {x ∈ Set.Icc a (a + 3 / 2) | W x ≤ 0}
    have hS_ne : S.Nonempty := by rcases hnot with ⟨x, hx, hxle⟩; exact ⟨x, hx, hxle⟩
    have hS_bdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    have hS_closed : IsClosed S := by
      have h2 := hW_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      exact h2
    set xm : ℝ := sInf S
    have hxm_mem : xm ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hxm_gt : a < xm := by
      rcases lt_or_eq_of_le hxm_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso; rw [← heq] at hxm_mem; linarith [hxm_mem.2]
    have hq_mono : MonotoneOn q (Set.Icc a xm) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a xm)
      · exact fun x hx => (hq_deriv x ⟨hx.1, le_trans hx.2 hxm_mem.1.2⟩).continuousAt.continuousWithinAt
      · exact fun x hx => (hq_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hxm_mem.1.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        rw [(hq_deriv x ⟨hxi.1, le_trans hxi.2 hxm_mem.1.2⟩).deriv]
        have hWx : 0 < W x := by
          obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
          have hxlt : x < xm := by
            have hy : x + ε / 2 ∈ Set.Icc a xm := hsub (by
              rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
              linarith)
            linarith [hy.2]
          by_contra hle; push Not at hle
          exact not_lt.mpr (csInf_le hS_bdd ⟨⟨hxi.1, le_trans hxi.2 hxm_mem.1.2⟩, hle⟩) hxlt
        exact div_nonneg hWx.le (sq_nonneg _)
    have hf_pos_on : ∀ x ∈ Set.Icc a xm, 0 < f x := by
      intro x hx
      have hqx : f a ≤ q x := by
        have hqa : q a = f a := by simp [q]
        rw [← hqa]
        exact hq_mono ⟨le_rfl, hxm_gt.le⟩ hx hx.1
      have hc := hcos_pos x ⟨hx.1, le_trans hx.2 hxm_mem.1.2⟩
      have hq_pos : 0 < f x / Real.cos (x - a) := lt_of_lt_of_le hfa hqx
      exact (div_pos_iff_of_pos_right hc).mp hq_pos
    have hW_mono : MonotoneOn W (Set.Icc a xm) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a xm)
      · exact hW_cont.mono (Set.Icc_subset_Icc_right hxm_mem.1.2)
      · exact fun x hx => (hW_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hxm_mem.1.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxi := interior_subset hx
        have hx' : x ∈ Set.Icc a (a + 3 / 2) := ⟨hxi.1, le_trans hxi.2 hxm_mem.1.2⟩
        rw [(hW_deriv x hx').deriv]
        exact mul_nonneg (hode x hx' (hf_pos_on x hxi)) (hcos_pos x hx').le
    have hge : W a ≤ W xm := hW_mono ⟨le_rfl, hxm_gt.le⟩ ⟨hxm_gt.le, le_rfl⟩ hxm_gt.le
    linarith [hxm_mem.2]
  have hq_mono_all : MonotoneOn q (Set.Icc a (a + 3 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a (a + 3 / 2))
    · exact fun x hx => (hq_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hq_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc a (a + 3 / 2) := interior_subset hx
      rw [(hq_deriv x hx').deriv]
      exact div_nonneg (hW_pos x hx').le (sq_nonneg _)
  intro x hx
  have hqx : f a ≤ q x := by
    have hqa : q a = f a := by simp [q]
    rw [← hqa]
    exact hq_mono_all ⟨le_rfl, by linarith⟩ hx hx.1
  have hc := hcos_pos x hx
  exact (div_pos_iff_of_pos_right hc).mp (lt_of_lt_of_le hfa hqx)

lemma Ak_pos_on_Ioc_xi1_add (k : ℕ) (hk : 1 ≤ k) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) :
    0 < Ak k ξ := by
  set ξ1 : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
  have hξ1_pos : 0 < ξ1 := Real.sqrt_pos.mpr (by positivity)
  have hξ1_sq : ξ1 ^ 2 = (k : ℝ) * ((k : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hAk0 : 0 < Ak k 0 := by
    dsimp [Ak]
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hsub : (∫ t in (0 : ℝ)..(1 / 2), (1 - t ^ 2) ^ k) + (∫ t in (1 / 2 : ℝ)..1, (1 - t ^ 2) ^ k) =
        ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ k :=
      intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ k).intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ k).intervalIntegrable (1 / 2) 1)
    have hpart2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (1 - t ^ 2) ^ k :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht => pow_nonneg (by nlinarith [ht.1, ht.2]) k
    have hpart1 : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k ≤ ∫ t in (0 : ℝ)..(1 / 2), (1 - t ^ 2) ^ k := by
      have hconst : (∫ _ in (0 : ℝ)..(1 / 2), (3 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
        simp [intervalIntegral.integral_const]
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous fun t : ℝ => (1 - t ^ 2) ^ k).intervalIntegrable 0 (1 / 2))
      intro t ht
      exact pow_le_pow_left₀ (by norm_num) (by nlinarith [ht.1, ht.2]) k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by positivity
    linarith
  have hAk_cont : Continuous (Ak k) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Ak k x).continuousAt
  have hAk'_cont : Continuous (deriv (Ak k)) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Ak_deriv k x).continuousAt
  have hnear : ∀ᶠ x in nhds (0 : ℝ), 0 < Ak k x ∧ 0 < ((k : ℝ) + 1) * Ak k x + x * deriv (Ak k) x := by
    have h1 : ∀ᶠ x in nhds (0 : ℝ), 0 < Ak k x := hAk_cont.continuousAt.eventually (lt_mem_nhds hAk0)
    have h2 : ContinuousAt (fun x => ((k : ℝ) + 1) * Ak k x + x * deriv (Ak k) x) 0 :=
      ((continuous_const.mul hAk_cont).add (continuous_id.mul hAk'_cont)).continuousAt
    have h2pos : 0 < ((k : ℝ) + 1) * Ak k 0 + 0 * deriv (Ak k) 0 := by
      rw [zero_mul, add_zero]; positivity
    exact h1.and (h2.eventually (lt_mem_nhds h2pos))
  rw [Metric.eventually_nhds_iff] at hnear
  rcases hnear with ⟨r, hr_pos, hr_prop⟩
  set δ : ℝ := min (r / 2) (min (ξ / 2) (ξ1 / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_ξ : δ ≤ ξ := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  have hδ_le_ξ1 : δ ≤ ξ1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  have hδ_ok := hr_prop (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
  have hyδ : 0 < yk k δ := mul_pos (pow_pos hδ_pos _) hδ_ok.1
  have hy'δ : 0 < deriv (yk k) δ := by
    rw [(hasDerivAt_yk k δ).deriv]
    have hfac : ((k : ℝ) + 1) * δ ^ k * Ak k δ + δ ^ (k + 1) * deriv (Ak k) δ =
        δ ^ k * (((k : ℝ) + 1) * Ak k δ + δ * deriv (Ak k) δ) := by rw [pow_succ]; ring
    rw [hfac]
    exact mul_pos (pow_pos hδ_pos _) hδ_ok.2
  have hy_cont' : Continuous (deriv (yk k)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_yk_deriv k x).continuousAt
  have hpos_I1 := ode_pos_on_convex_interval hδ_le_ξ1
    (fun x _ => (hasDerivAt_yk k x).differentiableAt)
    (fun x _ => (hasDerivAt_yk_deriv k x).differentiableAt)
    hy_cont'.continuousOn hyδ hy'δ
    (by
      intro x hx hfx
      have hx0 : 0 < x := lt_of_lt_of_le hδ_pos hx.1
      rw [yk_second_deriv k hx0.ne']
      have hge1 : 1 ≤ (k : ℝ) * ((k : ℝ) + 1) / x ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hx0), ← hξ1_sq]
        exact pow_le_pow_left₀ hx0.le hx.2 2
      exact mul_nonneg (by linarith) hfx.le)
  have hy_pos : 0 < yk k ξ := by
    rcases le_or_gt ξ ξ1 with hle | hgt
    · exact (hpos_I1 ξ ⟨hδ_le_ξ, hle⟩).1
    · have hξ1_both := hpos_I1 ξ1 ⟨hδ_le_ξ1, le_rfl⟩
      have hpos_I2 := wronskian_pos_on_Icc
        (fun x _ => (hasDerivAt_yk k x).differentiableAt)
        (fun x _ => (hasDerivAt_yk_deriv k x).differentiableAt)
        hy_cont'.continuousOn hξ1_both.1 hξ1_both.2
        (by
          intro x hx hfx
          have hx0 : 0 < x := lt_of_lt_of_le hξ1_pos hx.1
          rw [yk_second_deriv k hx0.ne']
          have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / x ^ 2 * yk k x := by positivity
          linarith)
      exact hpos_I2 ξ ⟨hgt.le, hξ1⟩
  dsimp [yk] at hy_pos
  exact (mul_pos_iff_of_pos_left (pow_pos hξ0 _)).mp hy_pos

lemma vk_pos_on_regime2 (k : ℕ) (hk : 3 ≤ k) {ξ : ℝ}
    (hξ0 : Real.sqrt (4 * (k : ℝ) + 6) ≤ ξ)
    (hξ1 : ξ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) :
    0 < vk k ξ := by
  set ξ0 : ℝ := Real.sqrt (4 * (k : ℝ) + 6)
  set ξ2 : ℝ := Real.sqrt (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hξ0_pos : 0 < ξ0 := Real.sqrt_pos.mpr (by positivity)
  have hξ2_pos : 0 < ξ2 := Real.sqrt_pos.mpr (by positivity)
  have hξ2_sq : ξ2 ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := Real.sq_sqrt (by positivity)
  have hξ0_lt_ξ2 : ξ0 < ξ2 := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hξ_le_ξ2_add : ξ ≤ ξ2 + 3 / 2 := by
    have hle : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) ≤ ξ2 := by
      apply Real.sqrt_le_sqrt; nlinarith
    linarith
  have hvk_cont : Continuous (vk k) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_vk k x).continuousAt
  have hvk0 : vk k 0 < 0 := by
    rw [vk_at_zero]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hnear0 : ∀ᶠ x in nhds (0 : ℝ), vk k x < 0 := hvk_cont.continuousAt.eventually (gt_mem_nhds hvk0)
  rw [Metric.eventually_nhds_iff] at hnear0
  rcases hnear0 with ⟨r, hr_pos, hr_prop⟩
  set ξa : ℝ := min (r / 2) (ξ0 / 2)
  have hξa_pos : 0 < ξa := by positivity
  have hξa_lt_ξ0 : ξa < ξ0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hza_neg : zk k ξa < 0 := by
    have hvka : vk k ξa < 0 := hr_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hξa_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    exact mul_neg_of_pos_of_neg (pow_pos hξa_pos _) hvka
  have hz0_pos : 0 < zk k ξ0 := mul_pos (pow_pos hξ0_pos _) (vk_at_xi0_pos k (by omega))
  have hz_cont : Continuous (zk k) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_zk k x).continuousAt
  have hz'_cont : Continuous (deriv (zk k)) := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_zk_deriv k x).continuousAt
  let S0 : Set ℝ := {x ∈ Set.Icc ξa ξ0 | 0 ≤ zk k x}
  have hS0_ne : S0.Nonempty := ⟨ξ0, ⟨hξa_lt_ξ0.le, le_rfl⟩, hz0_pos.le⟩
  have hS0_bdd : BddBelow S0 := ⟨ξa, fun x hx => hx.1.1⟩
  have hS0_closed : IsClosed S0 := by
    exact hz_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
  set ξs : ℝ := sInf S0
  have hξs_mem : ξs ∈ S0 := hS0_closed.csInf_mem hS0_ne hS0_bdd
  have hξs_gt : ξa < ξs := by
    rcases lt_or_eq_of_le hξs_mem.1.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hξs_mem; linarith [hξs_mem.2]
  have hξs_pos : 0 < ξs := lt_trans hξa_pos hξs_gt
  have hξs_lt_ξ0 : ξs < ξ0 := by
    have hnear : ∀ᶠ x in nhds ξ0, 0 < zk k x := hz_cont.continuousAt.eventually (lt_mem_nhds hz0_pos)
    rw [Metric.eventually_nhds_iff] at hnear
    rcases hnear with ⟨ε, hε_pos, hε_prop⟩
    set x1 : ℝ := max ξa (ξ0 - ε / 2)
    have hx1_lt : x1 < ξ0 := max_lt hξa_lt_ξ0 (by linarith)
    have hx1_mem : x1 ∈ S0 := by
      refine ⟨⟨le_max_left _ _, hx1_lt.le⟩, (hε_prop (y := x1) ?_).le⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : ξ0 - ε / 2 ≤ x1 := le_max_right _ _; linarith
      · linarith
    exact lt_of_le_of_lt (csInf_le hS0_bdd hx1_mem) hx1_lt
  have hzs_eq : zk k ξs = 0 := by
    refine le_antisymm ?_ hξs_mem.2
    by_contra hpos; push_neg at hpos
    have hnear : ∀ᶠ x in nhds ξs, 0 < zk k x := hz_cont.continuousAt.eventually (lt_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hnear
    rcases hnear with ⟨ε, hε_pos, hε_prop⟩
    set x1 : ℝ := max ξa (ξs - ε / 2)
    have hx1_lt : x1 < ξs := max_lt hξs_gt (by linarith)
    have hx1_mem : x1 ∈ S0 := by
      refine ⟨⟨le_max_left _ _, le_trans hx1_lt.le hξs_mem.1.2⟩, (hε_prop (y := x1) ?_).le⟩
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : ξs - ε / 2 ≤ x1 := le_max_right _ _; linarith
      · linarith
    exact not_lt.mpr (csInf_le hS0_bdd hx1_mem) hx1_lt
  have hz's_nn : 0 ≤ deriv (zk k) ξs := by
    have hslope := (hasDerivAt_zk k ξs).differentiableAt.hasDerivAt.tendsto_slope_zero_left
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hξs_gt)] with t ht
    have hzx_neg : zk k (ξs + t) < 0 := by
      by_contra hge; push Not at hge
      have hx_mem : ξs + t ∈ S0 := ⟨⟨by linarith [ht.1], le_trans (by linarith [ht.2]) hξs_mem.1.2⟩, hge⟩
      exact not_lt.mpr (csInf_le hS0_bdd hx_mem) (by linarith [ht.2])
    rw [hzs_eq, sub_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) hzx_neg.le
  have hz''_cont : ContinuousOn (deriv (deriv (zk k))) (Set.Ioi 0) := by
    have heq : Set.EqOn (deriv (deriv (zk k)))
        (fun x => x ^ (k - 1) + (((k : ℝ) + 1) * ((k : ℝ) + 2) / x ^ 2 - 1) * zk k x) (Set.Ioi 0) :=
      fun x hx => zk_second_deriv k (by omega) hx.ne'
    refine ContinuousOn.congr ?_ heq
    have hinv : ContinuousOn (fun x : ℝ => ((k : ℝ) + 1) * ((k : ℝ) + 2) / x ^ 2) (Set.Ioi 0) :=
      continuousOn_const.div (continuous_pow 2).continuousOn (fun x hx => pow_ne_zero 2 hx.ne')
    exact ((continuous_pow (k - 1)).continuousOn).add ((hinv.sub continuousOn_const).mul hz_cont.continuousOn)
  have hz''s_pos : 0 < deriv (deriv (zk k)) ξs := by
    rw [zk_second_deriv k (by omega) hξs_pos.ne', hzs_eq, mul_zero, add_zero]
    exact pow_pos hξs_pos _
  have hnear_dd : ∀ᶠ x in nhds ξs, 0 < deriv (deriv (zk k)) x :=
    (hz''_cont.continuousAt (isOpen_Ioi.mem_nhds hξs_pos)).eventually (lt_mem_nhds hz''s_pos)
  rw [Metric.eventually_nhds_iff] at hnear_dd
  rcases hnear_dd with ⟨ε, hε_pos, hε_prop⟩
  set δ : ℝ := min (ε / 2) (min ((ξ0 - ξs) / 2) ((ξ2 - ξs) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith [hξ0_lt_ξ2]))
  have hξs_δ_le_ξ0 : ξs + δ ≤ ξ0 := by
    have : δ ≤ (ξ0 - ξs) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hξs_δ_le_ξ2 : ξs + δ ≤ ξ2 := le_trans hξs_δ_le_ξ0 hξ0_lt_ξ2.le
  have hz'_strict : StrictMonoOn (deriv (zk k)) (Set.Icc ξs (ξs + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ξs (ξs + δ))
    · exact hz'_cont.continuousOn
    · intro x hx
      have hxi := interior_subset hx
      refine hε_prop ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hxi.1])]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith [hxi.2]
  have hz'_pos_δ : 0 < deriv (zk k) (ξs + δ) :=
    lt_of_le_of_lt hz's_nn (hz'_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
  have hz_strict : StrictMonoOn (zk k) (Set.Icc ξs (ξs + δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ξs (ξs + δ))
    · exact hz_cont.continuousOn
    · intro x hx
      have hxi := interior_subset hx
      obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hxgt : ξs < x := by
        have hy : x - η / 2 ∈ Set.Icc ξs (ξs + δ) := hsub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
          linarith)
        linarith [hy.1]
      exact lt_of_le_of_lt hz's_nn (hz'_strict ⟨le_rfl, by linarith⟩ hxi hxgt)
  have hz_pos_δ : 0 < zk k (ξs + δ) := by
    rw [← hzs_eq]
    exact hz_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hpos_I1 := ode_pos_on_convex_interval hξs_δ_le_ξ2
    (fun x _ => (hasDerivAt_zk k x).differentiableAt)
    (fun x _ => (hasDerivAt_zk_deriv k x).differentiableAt)
    hz'_cont.continuousOn hz_pos_δ hz'_pos_δ
    (by
      intro x hx hfx
      have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
      rw [zk_second_deriv k (by omega) hx0.ne']
      have hge1 : 1 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / x ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hx0), ← hξ2_sq]
        exact pow_le_pow_left₀ hx0.le hx.2 2
      have h1 : 0 ≤ x ^ (k - 1) := pow_nonneg hx0.le _
      have h2 : 0 ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2) / x ^ 2 - 1) * zk k x := mul_nonneg (by linarith) hfx.le
      linarith)
  have hz_pos : 0 < zk k ξ := by
    rcases le_or_gt ξ ξ2 with hle | hgt
    · exact (hpos_I1 ξ ⟨le_trans hξs_δ_le_ξ0 hξ0, hle⟩).1
    · have hξ2_both := hpos_I1 ξ2 ⟨hξs_δ_le_ξ2, le_rfl⟩
      have hpos_I2 := wronskian_pos_on_Icc
        (fun x _ => (hasDerivAt_zk k x).differentiableAt)
        (fun x _ => (hasDerivAt_zk_deriv k x).differentiableAt)
        hz'_cont.continuousOn hξ2_both.1 hξ2_both.2
        (by
          intro x hx hfx
          have hx0 : 0 < x := lt_of_lt_of_le hξ2_pos hx.1
          rw [zk_second_deriv k (by omega) hx0.ne']
          have h1 : 0 ≤ x ^ (k - 1) := pow_nonneg hx0.le _
          have h2 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / x ^ 2 * zk k x := by positivity
          linarith)
      exact hpos_I2 ξ ⟨hgt.le, hξ_le_ξ2_add⟩
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hξ0_pos hξ0
  dsimp [zk] at hz_pos
  exact (mul_pos_iff_of_pos_left (pow_pos hξ_pos _)).mp hz_pos

lemma regime2_nonneg (k : ℕ) (hk : 3 ≤ k) (c : ℝ) (hc0 : 0 ≤ c)
    (ξ : ℝ) (hξ0 : Real.sqrt (4 * (k : ℝ) + 6) ≤ ξ)
    (hξ1 : ξ ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) :
    0 ≤ Ak k ξ + c * vk k ξ := by
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hξ0
  have hA := Ak_pos_on_Ioc_xi1_add k (by omega) hξ_pos hξ1
  have hv := vk_pos_on_regime2 k hk hξ0 hξ1
  nlinarith

/-! ## Section E: Regime 3A (Energy Monotonicity + 4-IBP TV for k ≥ 19) -/

noncomputable def Ey (k : ℕ) (ξ : ℝ) : ℝ :=
  (deriv (yk k) ξ) ^ 2 + (1 - (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 2) * (yk k ξ) ^ 2

lemma hasDerivAt_Ey (k : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (Ey k) (2 * (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 3 * (yk k ξ) ^ 2) ξ := by
  have hd1 : HasDerivAt (fun x => (deriv (yk k) x) ^ 2)
      (2 * deriv (yk k) ξ * deriv (deriv (yk k)) ξ) ξ := by
    have hd := (hasDerivAt_yk_deriv k ξ).differentiableAt.hasDerivAt.pow 2
    refine hd.congr_deriv ?_; ring
  have hd_inv : HasDerivAt (fun x : ℝ => 1 - (k : ℝ) * ((k : ℝ) + 1) / x ^ 2)
      (2 * (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 3) ξ := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ξ) ξ := by
      simpa using hasDerivAt_pow 2 ξ
    have hdiv := (hasDerivAt_const ξ ((k : ℝ) * ((k : ℝ) + 1))).div hpow (pow_ne_zero 2 hξ)
    have hd := (hasDerivAt_const ξ (1 : ℝ)).sub hdiv
    refine hd.congr_deriv ?_
    field_simp [hξ]; ring
  have hd2 : HasDerivAt (fun x => (1 - (k : ℝ) * ((k : ℝ) + 1) / x ^ 2) * (yk k x) ^ 2)
      ((2 * (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 3) * (yk k ξ) ^ 2 +
        (1 - (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 2) * (2 * yk k ξ * deriv (yk k) ξ)) ξ := by
    have hy2 := (hasDerivAt_yk k ξ).differentiableAt.hasDerivAt.pow 2
    have hmul := hd_inv.mul hy2
    refine hmul.congr_deriv ?_; simp only [Pi.pow_apply]; ring
  have hsum := hd1.add hd2
  refine hsum.congr_deriv ?_
  rw [yk_second_deriv k hξ]
  ring

lemma Ey_monotoneOn (k : ℕ) : MonotoneOn (Ey k) (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact (hasDerivAt_Ey k hx0).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioi (0 : ℝ) := interior_subset hx
    exact (hasDerivAt_Ey k (ne_of_gt hx')).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioi (0 : ℝ) := interior_subset hx
    rw [(hasDerivAt_Ey k (ne_of_gt hx')).deriv]
    exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hx'.le 3)) (sq_nonneg _)

lemma yk_asymptotic : ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : ℝ, 1 ≤ ξ →
    |yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2)| ≤ C / ξ
  | 0 => ⟨0, fun ξ hξ => by
      dsimp [yk]
      simp only [pow_zero, Nat.cast_zero, Nat.cast_one, mul_one, one_mul, zero_mul, zero_div, sub_zero, pow_one]
      rw [Ak_zero ξ, sub_self, abs_zero]⟩
  | 1 => ⟨2, fun ξ hξ => by
      dsimp [yk]
      have hξ0 : ξ ≠ 0 := by linarith
      have h1 := Ak_one ξ
      have heq : ξ ^ 2 * Ak 1 ξ - 2 * Real.sin (ξ - Real.pi / 2) = 2 * Real.sin ξ / ξ := by
        rw [Real.sin_sub_pi_div_two]
        apply mul_left_cancel₀ hξ0
        rw [mul_div_cancel₀ _ hξ0]
        linear_combination h1
      simp only [pow_one, Nat.cast_one, Nat.factorial_one, mul_one, one_mul]
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < ξ)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one ξ)) (by linarith)⟩
  | k + 2 => by
      obtain ⟨C1, hC1⟩ := yk_asymptotic (k + 1)
      obtain ⟨C0, hC0⟩ := yk_asymptotic k
      refine ⟨2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * (2 ^ (k + 1) * ((k + 1).factorial : ℝ) + |C1|) +
          4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * |C0|, fun ξ hξ => ?_⟩
      have hξ0 : ξ ≠ 0 := by linarith
      have h2 := Ak_two_step (k + 2) (by omega) ξ
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at h2
      have hrec : yk (k + 2) ξ = 2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ * yk (k + 1) ξ -
          4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * yk k ξ := by
        dsimp [yk]
        have hmul := congrArg (fun z => ξ ^ (k + 1) * z) h2
        push_cast at hmul ⊢
        rw [show ξ ^ (k + 3) * Ak (k + 2) ξ = ξ ^ (k + 1) * (ξ ^ 2 * Ak (k + 2) ξ) by ring, hmul]
        field_simp [hξ0]
        ring
      have hsin : Real.sin (ξ - ((k + 2 : ℕ) : ℝ) * Real.pi / 2) =
          -Real.sin (ξ - (k : ℝ) * Real.pi / 2) := by
        rw [show ξ - ((k + 2 : ℕ) : ℝ) * Real.pi / 2 = (ξ - (k : ℝ) * Real.pi / 2) - Real.pi by push_cast; ring,
          Real.sin_sub_pi]
      have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hmain : (2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) * Real.sin (ξ - ((k + 2 : ℕ) : ℝ) * Real.pi / 2) =
          -4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2)) := by
        rw [hsin, hfac, pow_add]; ring
      rw [hrec, hmain]
      have hdiff : 2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ * yk (k + 1) ξ -
            4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * yk k ξ -
            (-4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2))) =
          2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ * yk (k + 1) ξ -
            4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2)) := by
        ring
      rw [hdiff]
      have hy1_bound : |yk (k + 1) ξ| ≤ (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) + |C1| := by
        have hb := hC1 ξ hξ
        have htri := abs_sub_abs_le_abs_sub (yk (k + 1) ξ) ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (ξ - ((k + 1 : ℕ) : ℝ) * Real.pi / 2))
        have hsin1 : |(2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (ξ - ((k + 1 : ℕ) : ℝ) * Real.pi / 2)| ≤
            (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        have hC1' : C1 / ξ ≤ |C1| := by
          calc C1 / ξ ≤ |C1| / ξ := div_le_div_of_nonneg_right (le_abs_self C1) (by linarith)
            _ ≤ |C1| / 1 := div_le_div_of_nonneg_left (abs_nonneg C1) (by norm_num) hξ
            _ = |C1| := div_one _
        linarith
      have hy0_bound : |yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2)| ≤ |C0| / ξ :=
        le_trans (hC0 ξ hξ) (div_le_div_of_nonneg_right (le_abs_self C0) (by linarith))
      calc |2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ * yk (k + 1) ξ -
              4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2))|
          ≤ |2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ * yk (k + 1) ξ| +
              |4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2))| :=
            abs_sub _ _
        _ = (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ) * |yk (k + 1) ξ| +
              (4 * ((k : ℝ) + 2) * ((k : ℝ) + 1)) * |yk k ξ - (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sin (ξ - (k : ℝ) * Real.pi / 2)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ),
              abs_of_pos (by positivity : 0 < 4 * ((k : ℝ) + 2) * ((k : ℝ) + 1))]
        _ ≤ (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / ξ) * ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) + |C1|) +
              (4 * ((k : ℝ) + 2) * ((k : ℝ) + 1)) * (|C0| / ξ) := by
            gcongr
        _ = (2 * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) + |C1|) +
              4 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * |C0|) / ξ := by ring

lemma Ey_le_limit (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Ey k ξ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0⟩ := yk_asymptotic k
  obtain ⟨C1, hC1⟩ := yk_asymptotic (k + 1)
  have hEy_tend : Tendsto (Ey k) atTop (nhds (((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2)) := by
    let M : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
    let f0 : ℝ → ℝ := fun x => yk k x - M * Real.sin (x - (k : ℝ) * Real.pi / 2)
    let f1 : ℝ → ℝ := fun x => deriv (yk k) x - M * Real.cos (x - (k : ℝ) * Real.pi / 2)
    have hf0 : Tendsto f0 atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun x : ℝ => C0 / x) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        simpa [Real.norm_eq_abs] using hC0 x hx
      · simpa using tendsto_const_nhds.div_atTop tendsto_id
    have hf1_bound : ∀ x : ℝ, 1 ≤ x → |f1 x| ≤ (((k : ℝ) + 1) * (M + |C0|) + |C1| / (2 * ((k : ℝ) + 1))) / x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith
      rw [show f1 x = deriv (yk k) x - M * Real.cos (x - (k : ℝ) * Real.pi / 2) from rfl, yk_deriv_eq k hx0]
      have hcos : Real.cos (x - (k : ℝ) * Real.pi / 2) = -Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2) := by
        rw [show x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2 = (x - (k : ℝ) * Real.pi / 2) - Real.pi / 2 by push_cast; ring,
          Real.sin_sub_pi_div_two, neg_neg]
      have hM : 1 / (2 * ((k : ℝ) + 1)) * ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) = M := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; dsimp [M]; field_simp
      have heq : ((k : ℝ) + 1) / x * yk k x - 1 / (2 * ((k : ℝ) + 1)) * yk (k + 1) x -
            M * Real.cos (x - (k : ℝ) * Real.pi / 2) =
          ((k : ℝ) + 1) / x * yk k x - 1 / (2 * ((k : ℝ) + 1)) *
            (yk (k + 1) x - (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2)) := by
        rw [hcos]; linear_combination -Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2) * hM
      rw [heq]
      have hy0_b : |yk k x| ≤ M + |C0| := by
        have hb := hC0 x hx
        have htri := abs_sub_abs_le_abs_sub (yk k x) (M * Real.sin (x - (k : ℝ) * Real.pi / 2))
        have hsin0 : |M * Real.sin (x - (k : ℝ) * Real.pi / 2)| ≤ M := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        have hC0' : C0 / x ≤ |C0| := by
          calc C0 / x ≤ |C0| / x := div_le_div_of_nonneg_right (le_abs_self C0) (by linarith)
            _ ≤ |C0| / 1 := div_le_div_of_nonneg_left (abs_nonneg C0) (by norm_num) hx
            _ = |C0| := div_one _
        linarith
      have hy1_b : |yk (k + 1) x - (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2)| ≤ |C1| / x :=
        le_trans (hC1 x hx) (div_le_div_of_nonneg_right (le_abs_self C1) (by linarith))
      calc |((k : ℝ) + 1) / x * yk k x - 1 / (2 * ((k : ℝ) + 1)) *
              (yk (k + 1) x - (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2))|
          ≤ ((k : ℝ) + 1) / x * |yk k x| + 1 / (2 * ((k : ℝ) + 1)) *
              |yk (k + 1) x - (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * Real.sin (x - ((k + 1 : ℕ) : ℝ) * Real.pi / 2)| := by
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((k : ℝ) + 1) / x),
              abs_of_pos (by positivity : 0 < 1 / (2 * ((k : ℝ) + 1)))]
        _ ≤ ((k : ℝ) + 1) / x * (M + |C0|) + 1 / (2 * ((k : ℝ) + 1)) * (|C1| / x) := by gcongr
        _ = (((k : ℝ) + 1) * (M + |C0|) + |C1| / (2 * ((k : ℝ) + 1))) / x := by ring
    have hf1 : Tendsto f1 atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun x : ℝ => (((k : ℝ) + 1) * (M + |C0|) + |C1| / (2 * ((k : ℝ) + 1))) / x) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        simpa [Real.norm_eq_abs] using hf1_bound x hx
      · simpa using tendsto_const_nhds.div_atTop tendsto_id
    have hEy_eq : ∀ x : ℝ, x ≠ 0 → Ey k x - M ^ 2 =
        f1 x ^ 2 + 2 * M * Real.cos (x - (k : ℝ) * Real.pi / 2) * f1 x +
          f0 x ^ 2 + 2 * M * Real.sin (x - (k : ℝ) * Real.pi / 2) * f0 x -
          ((k : ℝ) * ((k : ℝ) + 1) / x ^ 2) * (yk k x) ^ 2 := by
      intro x _
      dsimp [Ey, f0, f1, M]
      have hM2 : M ^ 2 = M ^ 2 * (Real.sin (x - (k : ℝ) * Real.pi / 2) ^ 2 + Real.cos (x - (k : ℝ) * Real.pi / 2) ^ 2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hM2]
      dsimp [Ey, f0, f1, M]
      ring
    have hdiff_tend : Tendsto (fun x => Ey k x - M ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun x => f1 x ^ 2) atTop (nhds 0) := by simpa using hf1.pow 2
      have h2 : Tendsto (fun x => 2 * M * Real.cos (x - (k : ℝ) * Real.pi / 2) * f1 x) atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun x : ℝ => 2 * M * |f1 x|) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
        · refine Filter.Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
          calc 2 * M * |Real.cos (x - (k : ℝ) * Real.pi / 2)| * |f1 x|
              ≤ 2 * M * 1 * |f1 x| := by gcongr; exact Real.abs_cos_le_one _
            _ = 2 * M * |f1 x| := by ring
        · simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hf1).const_mul (2 * M)
      have h3 : Tendsto (fun x => f0 x ^ 2) atTop (nhds 0) := by simpa using hf0.pow 2
      have h4 : Tendsto (fun x => 2 * M * Real.sin (x - (k : ℝ) * Real.pi / 2) * f0 x) atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun x : ℝ => 2 * M * |f0 x|) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
        · refine Filter.Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
          calc 2 * M * |Real.sin (x - (k : ℝ) * Real.pi / 2)| * |f0 x|
              ≤ 2 * M * 1 * |f0 x| := by gcongr; exact Real.abs_sin_le_one _
            _ = 2 * M * |f0 x| := by ring
        · simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hf0).const_mul (2 * M)
      have h5 : Tendsto (fun x => ((k : ℝ) * ((k : ℝ) + 1) / x ^ 2) * (yk k x) ^ 2) atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun x : ℝ => ((k : ℝ) * ((k : ℝ) + 1) * (M + |C0|) ^ 2) / x ^ 2) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          have hy0_b : |yk k x| ≤ M + |C0| := by
            have hb := hC0 x hx
            have htri := abs_sub_abs_le_abs_sub (yk k x) (M * Real.sin (x - (k : ℝ) * Real.pi / 2))
            have hsin0 : |M * Real.sin (x - (k : ℝ) * Real.pi / 2)| ≤ M := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            have hC0' : C0 / x ≤ |C0| := by
              calc C0 / x ≤ |C0| / x := div_le_div_of_nonneg_right (le_abs_self C0) (by linarith)
                _ ≤ |C0| / 1 := div_le_div_of_nonneg_left (abs_nonneg C0) (by norm_num) hx
                _ = |C0| := div_one _
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / x ^ 2), abs_sq]
          have hsq : yk k x ^ 2 ≤ (M + |C0|) ^ 2 := by
            rw [← sq_abs (yk k x)]
            exact pow_le_pow_left₀ (abs_nonneg _) hy0_b 2
          calc (k : ℝ) * ((k : ℝ) + 1) / x ^ 2 * yk k x ^ 2
              ≤ (k : ℝ) * ((k : ℝ) + 1) / x ^ 2 * (M + |C0|) ^ 2 := by gcongr
            _ = ((k : ℝ) * ((k : ℝ) + 1) * (M + |C0|) ^ 2) / x ^ 2 := by ring
        · simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hcomb := (((h1.add h2).add h3).add h4).sub h5
      simp only [add_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact (hEy_eq x (by linarith)).symm
    convert hdiff_tend.add_const (M ^ 2) using 1
    · ext x; ring
    · simp [M]
  exact ge_of_tendsto hEy_tend (Filter.eventually_ge_atTop ξ |>.mono fun y hy =>
    Ey_monotoneOn k hξ (lt_of_lt_of_le hξ hy) hy)

lemma Ak_energy_bound (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) < ξ) :
    (ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1)) * ξ ^ (2 * k - 4) * (ξ ^ 2 * Ak k ξ) ^ 2 ≤
      ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := by
  have hξ_pos : 0 < ξ := lt_of_le_of_lt (Real.sqrt_nonneg _) hξ
  have hEy := Ey_le_limit k hξ_pos
  have h1 : (1 - (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 2) * (yk k ξ) ^ 2 ≤ Ey k ξ := by
    dsimp [Ey]; linarith [sq_nonneg (deriv (yk k) ξ)]
  have hle := le_trans h1 hEy
  have heq : (1 - (k : ℝ) * ((k : ℝ) + 1) / ξ ^ 2) * (yk k ξ) ^ 2 =
      (ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1)) * ξ ^ (2 * k - 4) * (ξ ^ 2 * Ak k ξ) ^ 2 := by
    dsimp [yk]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (m + 2) - 4 = 2 * m by omega]
    have hξ0 : ξ ≠ 0 := hξ_pos.ne'
    field_simp [hξ0]
    ring
  rw [← heq]
  exact hle

noncomputable def h0f (k : ℕ) (t : ℝ) : ℝ := t * (1 - t ^ 2) ^ k
noncomputable def h1f (k : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ k - 2 * (k : ℝ) * t ^ 2 * (1 - t ^ 2) ^ (k - 1)
noncomputable def h2f (k : ℕ) (t : ℝ) : ℝ :=
  -6 * (k : ℝ) * t * (1 - t ^ 2) ^ (k - 1) + 4 * (k : ℝ) * ((k : ℝ) - 1) * t ^ 3 * (1 - t ^ 2) ^ (k - 2)
noncomputable def h3f (k : ℕ) (t : ℝ) : ℝ :=
  -6 * (k : ℝ) * (1 - t ^ 2) ^ (k - 1) +
    24 * (k : ℝ) * ((k : ℝ) - 1) * t ^ 2 * (1 - t ^ 2) ^ (k - 2) -
    8 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * t ^ 4 * (1 - t ^ 2) ^ (k - 3)
noncomputable def h4f (k : ℕ) (t : ℝ) : ℝ :=
  4 * (k : ℝ) * ((k : ℝ) - 1) * t * (1 - t ^ 2) ^ (k - 4) *
    (15 * (1 - t ^ 2) ^ 2 - 20 * ((k : ℝ) - 2) * t ^ 2 * (1 - t ^ 2) +
      4 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 4)

private lemma hasDerivAt_h0f (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    HasDerivAt (h0f k) (h1f k t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hd := (hasDerivAt_id t).mul (hasDerivAt_one_sub_sq_pow (m + 3) t)
  refine hd.congr_deriv ?_
  dsimp [h1f]; simp [Nat.add_sub_cancel]; ring

private lemma hasDerivAt_h1f (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    HasDerivAt (h1f k) (h2f k t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hd1 := hasDerivAt_one_sub_sq_pow (m + 3) t
  have hd2 := ((hasDerivAt_pow 2 t).const_mul (2 * ((m + 4 : ℕ) : ℝ))).mul (hasDerivAt_one_sub_sq_pow (m + 2) t)
  have hd := hd1.sub hd2
  refine hd.congr_deriv ?_
  dsimp [h2f]; simp [Nat.add_sub_cancel]; ring

private lemma hasDerivAt_h2f (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    HasDerivAt (h2f k) (h3f k t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have heq : h2f (m + 4) = fun x =>
      (-6 * ((m + 4 : ℕ) : ℝ) * x) * (1 - x ^ 2) ^ (m + 3) +
      (4 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * x ^ 3) * (1 - x ^ 2) ^ (m + 2) := by
    funext x; dsimp [h2f]; push_cast; ring
  rw [heq]
  have hd1 := ((hasDerivAt_id t).const_mul (-6 * ((m + 4 : ℕ) : ℝ))).mul (hasDerivAt_one_sub_sq_pow (m + 2) t)
  have hd2 := ((hasDerivAt_pow 3 t).const_mul (4 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))).mul (hasDerivAt_one_sub_sq_pow (m + 1) t)
  have hd := hd1.add hd2
  refine hd.congr_deriv ?_
  dsimp [h3f]; simp [Nat.add_sub_cancel]; push_cast; ring

private lemma hasDerivAt_h3f (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    HasDerivAt (h3f k) (h4f k t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have heq : h3f (m + 4) = fun x =>
      (-6 * ((m + 4 : ℕ) : ℝ) * (1 - x ^ 2) ^ (m + 3)) +
      (24 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * x ^ 2) * (1 - x ^ 2) ^ (m + 2) -
      (8 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * x ^ 4) * (1 - x ^ 2) ^ (m + 1) := by
    funext x; dsimp [h3f]; push_cast; ring
  rw [heq]
  have hd1 := (hasDerivAt_one_sub_sq_pow (m + 2) t).const_mul (-6 * ((m + 4 : ℕ) : ℝ))
  have hd2 := ((hasDerivAt_pow 2 t).const_mul (24 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ))).mul (hasDerivAt_one_sub_sq_pow (m + 1) t)
  have hd3 := ((hasDerivAt_pow 4 t).const_mul (8 * ((m + 4 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))).mul (hasDerivAt_one_sub_sq_pow m t)
  have hd := (hd1.add hd2).sub hd3
  refine hd.congr_deriv ?_
  dsimp [h4f]; simp [Nat.add_sub_cancel]; rw [pow_succ (1 - t ^ 2) m, pow_succ (1 - t ^ 2) (m + 1)]; push_cast; ring

lemma vk_four_ibp (k : ℕ) (hk : 4 ≤ k) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * vk k ξ = 1 + (6 * (k : ℝ) - ∫ t in (0 : ℝ)..1, h4f k t * Real.cos (ξ * t)) / ξ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hc0 : Continuous (h0f (m + 4)) := by unfold h0f; fun_prop
  have hc1 : Continuous (h1f (m + 4)) := by unfold h1f; fun_prop
  have hc2 : Continuous (h2f (m + 4)) := by unfold h2f; fun_prop
  have hc3 : Continuous (h3f (m + 4)) := by unfold h3f; fun_prop
  have hc4 : Continuous (h4f (m + 4)) := by unfold h4f; fun_prop
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := h0f (m + 4)) (u' := h1f (m + 4))
    (v := fun t => Real.sin (ξ * t)) (v' := fun t => ξ * Real.cos (ξ * t))
    (fun t _ => hasDerivAt_h0f (m + 4) hk t)
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).sin.congr_deriv (by simp; ring))
    (hc1.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := h1f (m + 4)) (u' := h2f (m + 4))
    (v := fun t => -Real.cos (ξ * t)) (v' := fun t => ξ * Real.sin (ξ * t))
    (fun t _ => hasDerivAt_h1f (m + 4) hk t)
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).cos.neg.congr_deriv (by simp; ring))
    (hc2.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => ξ * Real.sin (ξ * t)).intervalIntegrable 0 1)
  have ibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := h2f (m + 4)) (u' := h3f (m + 4))
    (v := fun t => -Real.sin (ξ * t)) (v' := fun t => -ξ * Real.cos (ξ * t))
    (fun t _ => hasDerivAt_h2f (m + 4) hk t)
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).sin.neg.congr_deriv (by simp; ring))
    (hc3.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => -ξ * Real.cos (ξ * t)).intervalIntegrable 0 1)
  have ibp4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := h3f (m + 4)) (u' := h4f (m + 4))
    (v := fun t => Real.cos (ξ * t)) (v' := fun t => -ξ * Real.sin (ξ * t))
    (fun t _ => hasDerivAt_h3f (m + 4) hk t)
    (fun t _ => ((hasDerivAt_id t).const_mul ξ).cos.congr_deriv (by simp; ring))
    (hc4.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ => -ξ * Real.sin (ξ * t)).intervalIntegrable 0 1)
  have hb0 : h0f (m + 4) 0 = 0 ∧ h0f (m + 4) 1 = 0 := by
    simp [h0f]
  have hb1 : h1f (m + 4) 0 = 1 ∧ h1f (m + 4) 1 = 0 := by
    simp [h1f]
  have hb2 : h2f (m + 4) 0 = 0 ∧ h2f (m + 4) 1 = 0 := by
    simp [h2f]
  have hb3 : h3f (m + 4) 0 = -6 * ((m + 4 : ℕ) : ℝ) ∧ h3f (m + 4) 1 = 0 := by
    simp [h3f]
  rw [hb0.1, hb0.2] at ibp1
  rw [hb1.1, hb1.2] at ibp2
  rw [hb2.1, hb2.2] at ibp3
  rw [hb3.1, hb3.2] at ibp4
  simp only [mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, sub_zero, zero_sub, neg_zero] at ibp1 ibp2 ibp3 ibp4
  have e1 : (∫ t in (0 : ℝ)..1, h0f (m + 4) t * (ξ * Real.cos (ξ * t))) = -ξ * vk (m + 4) ξ := by
    dsimp [vk, Bk, h0f]
    rw [show (∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ (m + 4) * (ξ * Real.cos (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * (t * (1 - t ^ 2) ^ (m + 4) * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring, intervalIntegral.integral_const_mul]
    ring
  have e2 : (∫ t in (0 : ℝ)..1, h1f (m + 4) t * (ξ * Real.sin (ξ * t))) =
      ξ * ∫ t in (0 : ℝ)..1, h1f (m + 4) t * Real.sin (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, h1f (m + 4) t * (ξ * Real.sin (ξ * t))) =
      ∫ t in (0 : ℝ)..1, ξ * (h1f (m + 4) t * Real.sin (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring, intervalIntegral.integral_const_mul]
  have e2r : (∫ t in (0 : ℝ)..1, h2f (m + 4) t * -Real.cos (ξ * t)) =
      -∫ t in (0 : ℝ)..1, h2f (m + 4) t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have e3 : (∫ t in (0 : ℝ)..1, h2f (m + 4) t * (-ξ * Real.cos (ξ * t))) =
      -ξ * ∫ t in (0 : ℝ)..1, h2f (m + 4) t * Real.cos (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, h2f (m + 4) t * (-ξ * Real.cos (ξ * t))) =
      ∫ t in (0 : ℝ)..1, (-ξ) * (h2f (m + 4) t * Real.cos (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring, intervalIntegral.integral_const_mul]
  have e3r : (∫ t in (0 : ℝ)..1, h3f (m + 4) t * -Real.sin (ξ * t)) =
      -∫ t in (0 : ℝ)..1, h3f (m + 4) t * Real.sin (ξ * t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have e4 : (∫ t in (0 : ℝ)..1, h3f (m + 4) t * (-ξ * Real.sin (ξ * t))) =
      -ξ * ∫ t in (0 : ℝ)..1, h3f (m + 4) t * Real.sin (ξ * t) := by
    rw [show (∫ t in (0 : ℝ)..1, h3f (m + 4) t * (-ξ * Real.sin (ξ * t))) =
      ∫ t in (0 : ℝ)..1, (-ξ) * (h3f (m + 4) t * Real.sin (ξ * t)) from
        intervalIntegral.integral_congr fun t _ => by ring, intervalIntegral.integral_const_mul]
  rw [e1] at ibp1
  rw [e2, e2r] at ibp2
  rw [e3, e3r] at ibp3
  rw [e4] at ibp4
  apply mul_left_cancel₀ (pow_ne_zero 2 hξ)
  rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hξ)]
  linear_combination -ξ ^ 3 * ibp1 + ξ ^ 2 * ibp2 - ξ * ibp3 + ibp4

private lemma one_add_pow_ge_deg2 (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    1 + (n : ℝ) * s + (n : ℝ) * ((n : ℝ) - 1) / 2 * s ^ 2 ≤ (1 + s) ^ n := by
  have hbin := add_pow s 1 n
  rw [add_comm s 1] at hbin
  simp only [one_pow, mul_one] at hbin
  have hsub : Finset.range 3 ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  have hle : ∑ m ∈ Finset.range 3, s ^ m * ((n.choose m : ℕ) : ℝ) ≤ (1 + s) ^ n := by
    rw [hbin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul] at hle
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hdiv : (2 : ℕ) ∣ (m + 2) * (m + 2 - 1) := Nat.even_mul_pred_self (m + 2) |>.two_dvd
    rw [show m + 2 - 1 = m + 1 by omega] at hdiv ⊢
    rcases hdiv with ⟨q, hq⟩
    have hqR : ((m + 2 : ℕ) * (m + 1 : ℕ) : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast at hqR ⊢
    linarith
  rw [hc2] at hle
  linarith

private lemma one_add_pow_ge_deg4 (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : 4 ≤ n) :
    1 + (n : ℝ) * s + (n : ℝ) * ((n : ℝ) - 1) / 2 * s ^ 2 +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * s ^ 3 +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 * s ^ 4 ≤ (1 + s) ^ n := by
  have hbin := add_pow s 1 n
  rw [add_comm s 1] at hbin
  simp only [one_pow, mul_one] at hbin
  have hsub : Finset.range 5 ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  have hle : ∑ m ∈ Finset.range 5, s ^ m * ((n.choose m : ℕ) : ℝ) ≤ (1 + s) ^ n := by
    rw [hbin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul] at hle
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hchoose : ∀ r : ℕ, ((m + 4).choose r : ℝ) * (r.factorial : ℝ) = (Nat.descFactorial (m + 4) r : ℝ) := by
    intro r
    exact_mod_cast (mul_comm ((m + 4).choose r) r.factorial).trans (Nat.descFactorial_eq_factorial_mul_choose (m + 4) r).symm
  have hc2 : ((m + 4).choose 2 : ℝ) = ((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) - 1) / 2 := by
    have h := hchoose 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one] at h
    norm_num at h; push_cast at h ⊢; linarith
  have hc3 : ((m + 4).choose 3 : ℝ) = ((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) - 1) * (((m + 4 : ℕ) : ℝ) - 2) / 6 := by
    have h := hchoose 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    norm_num at h; push_cast at h ⊢; linarith
  have hc4 : ((m + 4).choose 4 : ℝ) = ((m + 4 : ℕ) : ℝ) * (((m + 4 : ℕ) : ℝ) - 1) * (((m + 4 : ℕ) : ℝ) - 2) * (((m + 4 : ℕ) : ℝ) - 3) / 24 := by
    have h := hchoose 4
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    norm_num at h; push_cast at h ⊢; linarith
  rw [hc2, hc3, hc4] at hle
  linarith

lemma h3f_le_5k (k : ℕ) (hk : 19 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    h3f k t ≤ 5 * (k : ℝ) := by
  set u : ℝ := 1 - t ^ 2
  have hu_pos : 0 < u := by nlinarith
  set s : ℝ := t ^ 2 / u
  have hs_nn : 0 ≤ s := div_nonneg (sq_nonneg t) hu_pos.le
  have h1s : 1 + s = 1 / u := by
    dsimp [s, u]; rw [one_add_div hu_pos.ne']; ring
  have hbin := one_add_pow_ge_deg2 s hs_nn (k - 1) (by omega)
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : 1 ≤ k := by omega
    rw [Nat.cast_sub this]; norm_num
  rw [hk1] at hbin
  set n : ℝ := (k : ℝ) - 1
  have hn18 : 18 ≤ n := by
    have : (19 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpoly : -6 + 24 * n * s - 8 * n * (n - 1) * s ^ 2 ≤
      5 * (1 + n * s + n * (n - 1) / 2 * s ^ 2) := by
    have hdiff : 5 * (1 + n * s + n * (n - 1) / 2 * s ^ 2) - (-6 + 24 * n * s - 8 * n * (n - 1) * s ^ 2) =
        11 - 19 * (n * s) + 21 / 2 * (n - 1) / n * (n * s) ^ 2 := by
      have hn0 : n ≠ 0 := by linarith
      field_simp [hn0]; ring
    have hcoef : (16 : ℝ) / 17 ≤ (n - 1) / n := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hsq : 0 ≤ 21 / 2 * (16 / 17) * (n * s) ^ 2 - 19 * (n * s) + 11 := by
      nlinarith [sq_nonneg (n * s - 19 * 17 / 336)]
    have hmul : 21 / 2 * (16 / 17) * (n * s) ^ 2 ≤ 21 / 2 * ((n - 1) / n) * (n * s) ^ 2 := by
      gcongr
    nlinarith [hdiff, hsq, hmul]
  have hnum_le : -6 + 24 * n * s - 8 * n * (n - 1) * s ^ 2 ≤ 5 * (1 + s) ^ (k - 1) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hbin (by norm_num))
  have hdiv : (-6 + 24 * n * s - 8 * n * (n - 1) * s ^ 2) / (1 + s) ^ (k - 1) ≤ 5 :=
    (div_le_iff₀ (pow_pos (by linarith : 0 < 1 + s) (k - 1))).mpr hnum_le
  have heq : h3f k t = (k : ℝ) * ((-6 + 24 * n * s - 8 * n * (n - 1) * s ^ 2) / (1 + s) ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    dsimp [h3f, s, n]
    rw [h1s]
    dsimp [u]
    have hu0 : (1 - t ^ 2) ≠ 0 := hu_pos.ne'
    push_cast
    simp only [one_div, inv_pow]
    field_simp [hu0]
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)).trans_eq (by ring)

lemma neg_h3f_le_2k (k : ℕ) (hk : 19 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hs_ge : 4 / ((k : ℝ) - 2) ≤ t ^ 2 / (1 - t ^ 2)) :
    -h3f k t ≤ 2 * (k : ℝ) := by
  set u : ℝ := 1 - t ^ 2
  have hu_pos : 0 < u := by nlinarith
  set s : ℝ := t ^ 2 / u
  have hs_nn : 0 ≤ s := div_nonneg (sq_nonneg t) hu_pos.le
  have h1s : 1 + s = 1 / u := by dsimp [s, u]; rw [one_add_div hu_pos.ne']; ring
  have hbin := one_add_pow_ge_deg4 s hs_nn (k - 1) (by omega)
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : 1 ≤ k := by omega
    rw [Nat.cast_sub this]; norm_num
  rw [hk1] at hbin
  set n : ℝ := (k : ℝ) - 1
  have hn18 : 18 ≤ n := by
    have : (19 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set y : ℝ := (n - 1) * s
  have hy4 : 4 ≤ y := by
    dsimp [y, n, s, u] at *
    have hk2 : 0 < (k : ℝ) - 2 := by linarith
    rw [div_le_div_iff₀ hk2 hu_pos] at hs_ge
    rw [show (k : ℝ) - 1 - 1 = (k : ℝ) - 2 by ring]
    calc 4 = 4 * u / u := (mul_div_cancel_right₀ 4 hu_pos.ne').symm
      _ ≤ t ^ 2 * ((k : ℝ) - 2) / u := by
          exact div_le_div_of_nonneg_right hs_ge hu_pos.le
      _ = ((k : ℝ) - 2) * (t ^ 2 / u) := by ring
  set z : ℝ := y - 4
  have hz0 : 0 ≤ z := by linarith
  have hpoly : 6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2 ≤
      2 * (1 + n * s + n * (n - 1) / 2 * s ^ 2 +
        n * (n - 1) * (n - 2) / 6 * s ^ 3 +
        n * (n - 1) * (n - 2) * (n - 3) / 24 * s ^ 4) := by
    have hrat1 : (n - 1) / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hrat2 : (16 : ℝ) / 17 ≤ (n - 2) / (n - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hrat3 : (15 : ℝ) / 17 ≤ (n - 3) / (n - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h_ident : (2 * (1 + n * s + n * (n - 1) / 2 * s ^ 2 +
          n * (n - 1) * (n - 2) / 6 * s ^ 3 +
          n * (n - 1) * (n - 2) * (n - 3) / 24 * s ^ 4) -
        (6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2)) * ((n - 1) / n) =
        -4 * ((n - 1) / n) + 26 * y - 7 * y ^ 2 + 1 / 3 * ((n - 2) / (n - 1)) * y ^ 3 +
          1 / 12 * (((n - 2) / (n - 1)) * ((n - 3) / (n - 1))) * y ^ 4 := by
      have hn0 : n ≠ 0 := by linarith
      have hn1 : n - 1 ≠ 0 := by linarith
      dsimp [y]
      field_simp [hn0, hn1]
      ring
    have hy_nn : 0 ≤ y := by linarith
    have h_low : -4 * 1 + 26 * y - 7 * y ^ 2 + 1 / 3 * (16 / 17) * y ^ 3 +
        1 / 12 * ((16 / 17) * (15 / 17)) * y ^ 4 ≤
        -4 * ((n - 1) / n) + 26 * y - 7 * y ^ 2 + 1 / 3 * ((n - 2) / (n - 1)) * y ^ 3 +
          1 / 12 * (((n - 2) / (n - 1)) * ((n - 3) / (n - 1))) * y ^ 4 := by
      have hm1 : (16 / 17 : ℝ) * (15 / 17) ≤ ((n - 2) / (n - 1)) * ((n - 3) / (n - 1)) :=
        mul_le_mul hrat2 hrat3 (by norm_num) (by linarith [hrat2])
      have ht1 : -4 * 1 ≤ -4 * ((n - 1) / n) := by linarith [hrat1]
      have ht3 : 1 / 3 * (16 / 17) * y ^ 3 ≤ 1 / 3 * ((n - 2) / (n - 1)) * y ^ 3 := by gcongr
      have ht4 : 1 / 12 * ((16 / 17) * (15 / 17)) * y ^ 4 ≤ 1 / 12 * (((n - 2) / (n - 1)) * ((n - 3) / (n - 1))) * y ^ 4 := by gcongr
      linarith
    have h_z : -4 * 1 + 26 * y - 7 * y ^ 2 + 1 / 3 * (16 / 17) * y ^ 3 +
        1 / 12 * ((16 / 17) * (15 / 17)) * y ^ 4 =
        22364 / 867 + 802 / 289 * z + 985 / 289 * z ^ 2 + 1232 / 867 * z ^ 3 + 20 / 289 * z ^ 4 := by
      rw [show y = z + 4 from by linarith]; ring
    have h_pos : 0 ≤ 22364 / 867 + 802 / 289 * z + 985 / 289 * z ^ 2 + 1232 / 867 * z ^ 3 + 20 / 289 * z ^ 4 := by
      positivity
    have hprod_nn : 0 ≤ (2 * (1 + n * s + n * (n - 1) / 2 * s ^ 2 +
          n * (n - 1) * (n - 2) / 6 * s ^ 3 +
          n * (n - 1) * (n - 2) * (n - 3) / 24 * s ^ 4) -
        (6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2)) * ((n - 1) / n) := by
      linarith [h_ident, h_low, h_z, h_pos]
    have hnn := nonneg_of_mul_nonneg_left hprod_nn (div_pos (by linarith) (by linarith))
    linarith
  have hnum_le : 6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2 ≤ 2 * (1 + s) ^ (k - 1) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hbin (by norm_num))
  have hdiv : (6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2) / (1 + s) ^ (k - 1) ≤ 2 :=
    (div_le_iff₀ (pow_pos (by linarith : 0 < 1 + s) (k - 1))).mpr hnum_le
  have heq : -h3f k t = (k : ℝ) * ((6 - 24 * n * s + 8 * n * (n - 1) * s ^ 2) / (1 + s) ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    dsimp [h3f, s, n]
    rw [h1s]
    dsimp [u]
    have hu0 : (1 - t ^ 2) ≠ 0 := hu_pos.ne'
    push_cast
    simp only [one_div, inv_pow]
    field_simp [hu0]
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)).trans_eq (by ring)

private lemma h4f_roots (k : ℕ) (hk : 19 ≤ k) :
    ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧ 4 / ((k : ℝ) - 2) ≤ t2 ^ 2 / (1 - t2 ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t1, 0 ≤ h4f k t) ∧
      (∀ t ∈ Set.Icc t1 t2, h4f k t ≤ 0) ∧
      (∀ t ∈ Set.Ico t2 1, 0 ≤ h4f k t) := by
  set aQ : ℝ := 4 * ((k : ℝ) - 2) * ((k : ℝ) - 3)
  set bQ : ℝ := -20 * ((k : ℝ) - 2)
  set cQ : ℝ := 15
  have haQ_pos : 0 < aQ := by
    have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [aQ]; nlinarith
  set Δ : ℝ := bQ ^ 2 - 4 * aQ * cQ
  have hΔ_pos : 0 < Δ := by
    have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [Δ, aQ, bQ, cQ]
    nlinarith
  set s1 : ℝ := (-bQ - Real.sqrt Δ) / (2 * aQ)
  set s2 : ℝ := (-bQ + Real.sqrt Δ) / (2 * aQ)
  have h2a_ne : 2 * aQ ≠ 0 := by linarith
  have hs1_root : aQ * s1 ^ 2 + bQ * s1 + cQ = 0 := by
    dsimp [s1]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    field_simp [h2a_ne]
    ring_nf
    rw [hsq]
    dsimp [Δ]
    ring
  have hs2_root : aQ * s2 ^ 2 + bQ * s2 + cQ = 0 := by
    dsimp [s2]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    field_simp [h2a_ne]
    ring_nf
    rw [hsq]
    dsimp [Δ]
    ring
  have hs1_pos : 0 < s1 := by
    dsimp [s1]
    refine div_pos ?_ (by linarith)
    have hnb : 0 < -bQ := by
      dsimp [bQ]
      have : (19 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hsqrt_lt : Real.sqrt Δ < -bQ := by
      rw [Real.sqrt_lt' hnb]
      dsimp [Δ]; nlinarith [haQ_pos]
    linarith
  have hs_mid_neg : aQ * (4 / ((k : ℝ) - 2)) ^ 2 + bQ * (4 / ((k : ℝ) - 2)) + cQ < 0 := by
    have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
    dsimp [aQ, bQ, cQ]
    field_simp [hk2]
    apply div_neg_of_neg_of_pos _ (by linarith)
    nlinarith
  have hs1_lt_s2 : s1 < s2 := by
    dsimp [s1, s2]
    apply div_lt_div_of_pos_right _ (by linarith)
    linarith [Real.sqrt_pos.mpr hΔ_pos]
  have hs_fact : ∀ s : ℝ, aQ * s ^ 2 + bQ * s + cQ = aQ * (s - s1) * (s - s2) := by
    intro s
    have hsum : s1 + s2 = -bQ / aQ := by dsimp [s1, s2]; field_simp [h2a_ne]; ring
    have hprod : s1 * s2 = cQ / aQ := by
      dsimp [s1, s2]
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      field_simp [h2a_ne, haQ_pos.ne']
      ring_nf
      rw [hsq]
      dsimp [Δ]
      ring
    have heq1 : aQ * (s1 + s2) = -bQ := by rw [hsum]; field_simp [haQ_pos.ne']
    have heq2 : aQ * (s1 * s2) = cQ := by rw [hprod]; field_simp [haQ_pos.ne']
    linear_combination s * heq1 - heq2
  have hs_mid_lt : 4 / ((k : ℝ) - 2) < s2 := by
    have hf := hs_fact (4 / ((k : ℝ) - 2))
    rw [hf] at hs_mid_neg
    have h12 : (4 / ((k : ℝ) - 2) - s1) * (4 / ((k : ℝ) - 2) - s2) < 0 := by
      nlinarith [haQ_pos]
    by_contra hle; push Not at hle
    have h2 : 0 ≤ 4 / ((k : ℝ) - 2) - s2 := by linarith
    have h1 : 0 ≤ 4 / ((k : ℝ) - 2) - s1 := by linarith [hs1_lt_s2]
    linarith [mul_nonneg h1 h2]
  set t1 : ℝ := Real.sqrt (s1 / (1 + s1))
  set t2 : ℝ := Real.sqrt (s2 / (1 + s2))
  have ht1_pos : 0 < t1 := Real.sqrt_pos.mpr (div_pos hs1_pos (by linarith))
  have ht1_lt_t2 : t1 < t2 := by
    apply Real.sqrt_lt_sqrt (div_nonneg hs1_pos.le (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith [hs1_lt_s2])]
    nlinarith [hs1_lt_s2]
  have ht2_lt1 : t2 < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [one_pow, div_lt_one (by linarith [hs1_pos, hs1_lt_s2])]
    linarith
  have ht1_sq : t1 ^ 2 / (1 - t1 ^ 2) = s1 := by
    have ht1_sq' : t1 ^ 2 = s1 / (1 + s1) := Real.sq_sqrt (div_nonneg hs1_pos.le (by linarith))
    rw [ht1_sq']
    field_simp [show (1 + s1) ≠ 0 by linarith]
    ring
  have ht2_sq : t2 ^ 2 / (1 - t2 ^ 2) = s2 := by
    have ht2_sq' : t2 ^ 2 = s2 / (1 + s2) := Real.sq_sqrt (div_nonneg (by linarith [hs1_pos, hs1_lt_s2]) (by linarith [hs1_pos, hs1_lt_s2]))
    rw [ht2_sq']
    field_simp [show (1 + s2) ≠ 0 by linarith [hs1_pos, hs1_lt_s2]]
    ring
  have h_quad_sign : ∀ t : ℝ, 0 ≤ t → t < 1 →
      h4f k t = 4 * (k : ℝ) * ((k : ℝ) - 1) * t * (1 - t ^ 2) ^ (k - 2) *
        aQ * (t ^ 2 / (1 - t ^ 2) - s1) * (t ^ 2 / (1 - t ^ 2) - s2) := by
    intro t ht0 ht1
    have hu_pos : 0 < 1 - t ^ 2 := by nlinarith
    have heq := hs_fact (t ^ 2 / (1 - t ^ 2))
    have hpow : (1 - t ^ 2) ^ (k - 2) = (1 - t ^ 2) ^ (k - 4) * (1 - t ^ 2) ^ 2 := by
      rw [← pow_add, show k - 4 + 2 = k - 2 by omega]
    have hmul : 15 * (1 - t ^ 2) ^ 2 - 20 * ((k : ℝ) - 2) * t ^ 2 * (1 - t ^ 2) +
        4 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 4 =
        (1 - t ^ 2) ^ 2 * (4 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * (t ^ 2 / (1 - t ^ 2)) ^ 2 +
          -20 * ((k : ℝ) - 2) * (t ^ 2 / (1 - t ^ 2)) + 15) := by
      field_simp [hu_pos.ne']; ring
    dsimp [h4f, aQ, bQ, cQ] at heq ⊢
    rw [hmul, heq, hpow]
    ring
  have h_ratio_mono : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y < 1 →
      x ^ 2 / (1 - x ^ 2) ≤ y ^ 2 / (1 - y ^ 2) := by
    intro x y hx0 hxy hy1
    have hx_u : 0 < 1 - x ^ 2 := by nlinarith
    have hy_u : 0 < 1 - y ^ 2 := by nlinarith
    rw [div_le_div_iff₀ hx_u hy_u]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h_pos1 : ∀ t ∈ Set.Icc (0 : ℝ) t1, 0 ≤ h4f k t := by
    intro t ht
    rw [h_quad_sign t ht.1 (lt_of_le_of_lt (le_trans ht.2 ht1_lt_t2.le) ht2_lt1)]
    have hs_le : t ^ 2 / (1 - t ^ 2) ≤ s1 := by
      rw [← ht1_sq]
      exact h_ratio_mono ht.1 ht.2 (lt_trans ht1_lt_t2 ht2_lt1)
    have hp1 : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * t * (1 - t ^ 2) ^ (k - 2) * aQ := by
      have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
      have hu0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, ht1_lt_t2, ht2_lt1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) ht.1) (pow_nonneg hu0 _)) haQ_pos.le
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp1 (by linarith)) (by linarith [hs1_lt_s2])
  have h_neg2 : ∀ t ∈ Set.Icc t1 t2, h4f k t ≤ 0 := by
    intro t ht
    rw [h_quad_sign t (le_trans ht1_pos.le ht.1) (lt_of_le_of_lt ht.2 ht2_lt1)]
    have hs_ge : s1 ≤ t ^ 2 / (1 - t ^ 2) := by
      rw [← ht1_sq]
      exact h_ratio_mono ht1_pos.le ht.1 (lt_of_le_of_lt ht.2 ht2_lt1)
    have hs_le : t ^ 2 / (1 - t ^ 2) ≤ s2 := by
      rw [← ht2_sq]
      exact h_ratio_mono (le_trans ht1_pos.le ht.1) ht.2 ht2_lt1
    have hp1 : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * t * (1 - t ^ 2) ^ (k - 2) * aQ := by
      have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
      have hu0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht1_pos, ht.1, ht.2, ht2_lt1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (le_trans ht1_pos.le ht.1)) (pow_nonneg hu0 _)) haQ_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp1 (by linarith)) (by linarith)
  have h_pos3 : ∀ t ∈ Set.Ico t2 1, 0 ≤ h4f k t := by
    intro t ht
    rw [h_quad_sign t (le_trans (le_trans ht1_pos.le ht1_lt_t2.le) ht.1) ht.2]
    have hs_ge : s2 ≤ t ^ 2 / (1 - t ^ 2) := by
      rw [← ht2_sq]
      exact h_ratio_mono (le_trans ht1_pos.le ht1_lt_t2.le) ht.1 ht.2
    have hp1 : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) * t * (1 - t ^ 2) ^ (k - 2) * aQ := by
      have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
      have hu0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht1_pos, ht1_lt_t2, ht.1, ht.2]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (le_trans (le_trans ht1_pos.le ht1_lt_t2.le) ht.1)) (pow_nonneg hu0 _)) haQ_pos.le
    exact mul_nonneg (mul_nonneg hp1 (by linarith [hs1_lt_s2])) (by linarith)
  exact ⟨t1, t2, ht1_pos, ht1_lt_t2, ht2_lt1, by rw [ht2_sq]; exact hs_mid_lt.le, h_pos1, h_neg2, h_pos3⟩

lemma h4f_L1_le_20k (k : ℕ) (hk : 19 ≤ k) :
    ∫ t in (0 : ℝ)..1, |h4f k t| ≤ 20 * (k : ℝ) := by
  obtain ⟨t1, t2, ht1_pos, ht1_lt_t2, ht2_lt1, ht2_lb, h_pos1, h_neg2, h_pos3⟩ := h4f_roots k hk
  have h_pos3_all : ∀ t ∈ Set.Icc t2 1, 0 ≤ h4f k t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact h_pos3 t ⟨ht.1, hlt⟩
    · dsimp [h4f]
      rw [show (1 : ℝ) - 1 ^ 2 = 0 from by norm_num, zero_pow (by omega : k - 4 ≠ 0)]
      norm_num
  have hc4 : Continuous (h4f k) := by
    change Continuous (fun t => h4f k t)
    dsimp [h4f]; fun_prop
  have hc_abs : Continuous fun t => |h4f k t| := hc4.abs
  have hsplit1 : (∫ t in (0 : ℝ)..t2, |h4f k t|) + (∫ t in t2..1, |h4f k t|) = ∫ t in (0 : ℝ)..1, |h4f k t| :=
    intervalIntegral.integral_add_adjacent_intervals (hc_abs.intervalIntegrable 0 t2) (hc_abs.intervalIntegrable t2 1)
  have hsplit2 : (∫ t in (0 : ℝ)..t1, |h4f k t|) + (∫ t in t1..t2, |h4f k t|) = ∫ t in (0 : ℝ)..t2, |h4f k t| :=
    intervalIntegral.integral_add_adjacent_intervals (hc_abs.intervalIntegrable 0 t1) (hc_abs.intervalIntegrable t1 t2)
  have hint1 : ∫ t in (0 : ℝ)..t1, |h4f k t| = h3f k t1 - h3f k 0 := by
    have hcon : ∫ t in (0 : ℝ)..t1, |h4f k t| = ∫ t in (0 : ℝ)..t1, h4f k t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ht1_pos.le] at ht
      exact abs_of_nonneg (h_pos1 t ht)
    rw [hcon]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_h3f k (by omega) t) (hc4.intervalIntegrable 0 t1)
  have hint2 : ∫ t in t1..t2, |h4f k t| = h3f k t1 - h3f k t2 := by
    have hcon : ∫ t in t1..t2, |h4f k t| = ∫ t in t1..t2, -h4f k t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ht1_lt_t2.le] at ht
      exact abs_of_nonpos (h_neg2 t ht)
    rw [hcon, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_h3f k (by omega) t) (hc4.intervalIntegrable t1 t2)]
    ring
  have hint3 : ∫ t in t2..1, |h4f k t| = h3f k 1 - h3f k t2 := by
    have hcon : ∫ t in t2..1, |h4f k t| = ∫ t in t2..1, h4f k t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ht2_lt1.le] at ht
      exact abs_of_nonneg (h_pos3_all t ht)
    rw [hcon]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_h3f k (by omega) t) (hc4.intervalIntegrable t2 1)
  have hb3_0 : h3f k 0 = -6 * (k : ℝ) := by
    dsimp [h3f]; norm_num
  have hb3_1 : h3f k 1 = 0 := by
    have h1 : k - 1 ≠ 0 := by omega
    have h2 : k - 2 ≠ 0 := by omega
    have h3 : k - 3 ≠ 0 := by omega
    dsimp [h3f]
    rw [show (1 : ℝ) - 1 ^ 2 = 0 from by norm_num, zero_pow h1, zero_pow h2, zero_pow h3]
    ring
  have htot : ∫ t in (0 : ℝ)..1, |h4f k t| = 6 * (k : ℝ) + 2 * h3f k t1 - 2 * h3f k t2 := by
    rw [← hsplit1, ← hsplit2, hint1, hint2, hint3, hb3_0, hb3_1]
    ring
  have ht1_u := h3f_le_5k k hk ht1_pos.le (lt_trans ht1_lt_t2 ht2_lt1)
  have ht2_l := neg_h3f_le_2k k hk (le_trans ht1_pos.le ht1_lt_t2.le) ht2_lt1 ht2_lb
  rw [htot]
  linarith [ht1_u, ht2_l]

noncomputable def Rk (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 / (((k : ℝ) + 19 / 10) ^ (2 * k - 4) * (3 * (k : ℝ)))

lemma Rk_le_one_tenth (k : ℕ) (hk : 19 ≤ k) : Rk k ≤ 1 / 10 := by
  induction k, hk using Nat.le_induction with
  | base =>
      dsimp [Rk]
      norm_num [Nat.factorial]
  | succ k hk ih =>
      have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
      have ha_pos : 0 < 1 / ((k : ℝ) + 19 / 10) := by positivity
      have hbin : 4 ≤ (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) := by
        have h3 : (1 + (2 * k - 4 : ℕ) * (1 / ((k : ℝ) + 19 / 10)) +
            (2 * k - 4 : ℕ) * ((2 * k - 4 : ℕ) - 1) / 2 * (1 / ((k : ℝ) + 19 / 10)) ^ 2 +
            (2 * k - 4 : ℕ) * ((2 * k - 4 : ℕ) - 1) * ((2 * k - 4 : ℕ) - 2) / 6 * (1 / ((k : ℝ) + 19 / 10)) ^ 3) ≤
            (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) := by
          have h4 := one_add_pow_ge_deg4 (1 / ((k : ℝ) + 19 / 10)) ha_pos.le (2 * k - 4) (by omega)
          have hdrop : 0 ≤ ((2 * k - 4 : ℕ) : ℝ) * (((2 * k - 4 : ℕ) : ℝ) - 1) *
              (((2 * k - 4 : ℕ) : ℝ) - 2) * (((2 * k - 4 : ℕ) : ℝ) - 3) / 24 *
              (1 / ((k : ℝ) + 19 / 10)) ^ 4 := by
            have hN' : (34 : ℝ) ≤ ((2 * k - 4 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; linarith
            exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)) (by norm_num)) (by positivity)
          linarith
        have hN : ((2 * k - 4 : ℕ) : ℝ) = 2 * (k : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hN] at h3
        have hd_pos : 0 < ((k : ℝ) + 19 / 10) ^ 3 := by positivity
        have h_num : 4 * ((k : ℝ) + 19 / 10) ^ 3 ≤
            ((k : ℝ) + 19 / 10) ^ 3 * (1 + (2 * (k : ℝ) - 4) * (1 / ((k : ℝ) + 19 / 10)) +
              (2 * (k : ℝ) - 4) * ((2 * (k : ℝ) - 4) - 1) / 2 * (1 / ((k : ℝ) + 19 / 10)) ^ 2 +
              (2 * (k : ℝ) - 4) * ((2 * (k : ℝ) - 4) - 1) * ((2 * (k : ℝ) - 4) - 2) / 6 * (1 / ((k : ℝ) + 19 / 10)) ^ 3) := by
          field_simp
          nlinarith [sq_nonneg ((k : ℝ) - 19)]
        have hdiv : 4 ≤ 1 + (2 * (k : ℝ) - 4) * (1 / ((k : ℝ) + 19 / 10)) +
            (2 * (k : ℝ) - 4) * ((2 * (k : ℝ) - 4) - 1) / 2 * (1 / ((k : ℝ) + 19 / 10)) ^ 2 +
            (2 * (k : ℝ) - 4) * ((2 * (k : ℝ) - 4) - 1) * ((2 * (k : ℝ) - 4) - 2) / 6 * (1 / ((k : ℝ) + 19 / 10)) ^ 3 := by
          rw [← mul_le_mul_iff_right₀ hd_pos]
          linarith [h_num]
        linarith
      have hfac_le : 4 * (k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 29 / 10) ^ 2 ≤
          (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) := by
        have hlt4 : 4 * (k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) + 29 / 10) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      have hstep : Rk (k + 1) ≤ Rk k := by
        dsimp [Rk]
        rw [show 2 * (k + 1) - 4 = (2 * k - 4) + 2 by omega, Nat.factorial_succ, pow_succ (2 : ℝ) k]
        push_cast
        have hpow_eq : ((k : ℝ) + 1 + 19 / 10) ^ (2 * k - 4 + 2) =
            ((k : ℝ) + 29 / 10) ^ 2 * ((k : ℝ) + 19 / 10) ^ (2 * k - 4) *
              (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) := by
          have h1 : (k : ℝ) + 1 + 19 / 10 = ((k : ℝ) + 19 / 10) * (1 + 1 / ((k : ℝ) + 19 / 10)) := by
            field_simp; ring
          have h2 : ((k : ℝ) + 1 + 19 / 10) ^ 2 = ((k : ℝ) + 29 / 10) ^ 2 := by ring
          rw [pow_add, h2, h1, mul_pow]
          ring
        rw [hpow_eq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnum_eq : ((2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k.factorial : ℝ))) ^ 2 =
            ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 * (4 * ((k : ℝ) + 1) ^ 2) := by ring
        rw [hnum_eq]
        have h_ineq : 4 * ((k : ℝ) + 1) ^ 2 * (3 * (k : ℝ)) ≤
            ((k : ℝ) + 29 / 10) ^ 2 * (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) * (3 * ((k : ℝ) + 1)) := by
          have h1 : 4 * (k : ℝ) * ((k : ℝ) + 1) ≤
              ((k : ℝ) + 29 / 10) ^ 2 * (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) :=
            (div_le_iff₀' (by positivity)).mp hfac_le
          have h2 : 3 * ((k : ℝ) + 1) ≥ 0 := by positivity
          nlinarith
        have hmul1 : 4 * ((k : ℝ) + 1) ^ 2 * (3 * (k : ℝ)) *
            (((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 * ((k : ℝ) + 19 / 10) ^ (2 * k - 4)) ≤
            ((k : ℝ) + 29 / 10) ^ 2 * (1 + 1 / ((k : ℝ) + 19 / 10)) ^ (2 * k - 4) * (3 * ((k : ℝ) + 1)) *
              (((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 * ((k : ℝ) + 19 / 10) ^ (2 * k - 4)) :=
          mul_le_mul_of_nonneg_right h_ineq (by positivity)
        linarith [hmul1]
      exact le_trans hstep ih

lemma regime3A_nonneg (k : ℕ) (hk : 19 ≤ k) (c : ℝ) (hc0 : 30 / 31 ≤ c)
    (ξ : ℝ) (hξ : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2 ≤ ξ) :
    0 ≤ Ak k ξ + c * vk k ξ := by
  have hkR : (19 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt_gt : (k : ℝ) + 4 / 10 ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hξ_ge_k19 : (k : ℝ) + 19 / 10 ≤ ξ := by linarith
  have hξ_pos : 0 < ξ := by linarith
  have hξ_gt_sqrt : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) < ξ := by linarith
  have hξ2_sub : 3 * (k : ℝ) ≤ ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1) := by
    have h1 : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
    have h2 : (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) ^ 2 ≤ ξ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hξ 2
    have hsq : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hAk_sq : (ξ ^ 2 * Ak k ξ) ^ 2 ≤ Rk k := by
    have hE := Ak_energy_bound k (by omega) hξ_gt_sqrt
    have hden_pos : 0 < ((k : ℝ) + 19 / 10) ^ (2 * k - 4) * (3 * (k : ℝ)) := by positivity
    have hden_le : ((k : ℝ) + 19 / 10) ^ (2 * k - 4) * (3 * (k : ℝ)) ≤
        ξ ^ (2 * k - 4) * (ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1)) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_ge_k19 _) hξ2_sub (by positivity) (by positivity)
    have hmul : ((k : ℝ) + 19 / 10) ^ (2 * k - 4) * (3 * (k : ℝ)) * (ξ ^ 2 * Ak k ξ) ^ 2 ≤
        ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := by
      calc ((k : ℝ) + 19 / 10) ^ (2 * k - 4) * (3 * (k : ℝ)) * (ξ ^ 2 * Ak k ξ) ^ 2
          ≤ ξ ^ (2 * k - 4) * (ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1)) * (ξ ^ 2 * Ak k ξ) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hden_le (sq_nonneg _)
        _ = (ξ ^ 2 - (k : ℝ) * ((k : ℝ) + 1)) * ξ ^ (2 * k - 4) * (ξ ^ 2 * Ak k ξ) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := hE
    rw [Rk, le_div_iff₀' hden_pos]
    exact hmul
  have hAk_le : (ξ ^ 2 * Ak k ξ) ^ 2 ≤ 1 / 10 := le_trans hAk_sq (Rk_le_one_tenth k hk)
  have hvk_ibp := vk_four_ibp k (by omega) hξ_pos.ne'
  have hL1 := h4f_L1_le_20k k hk
  have hcos_b : |∫ t in (0 : ℝ)..1, h4f k t * Real.cos (ξ * t)| ≤ 20 * (k : ℝ) := by
    calc |∫ t in (0 : ℝ)..1, h4f k t * Real.cos (ξ * t)|
        ≤ ∫ t in (0 : ℝ)..1, |h4f k t * Real.cos (ξ * t)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, |h4f k t| := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            ((by dsimp [h4f]; fun_prop : Continuous fun t => |h4f k t * Real.cos (ξ * t)|).intervalIntegrable 0 1)
            ((by dsimp [h4f]; fun_prop : Continuous fun t => |h4f k t|).intervalIntegrable 0 1)
          intro t _
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ 20 * (k : ℝ) := hL1
  have hvk_lb : 1 - 14 * (k : ℝ) / ξ ^ 2 ≤ ξ ^ 2 * vk k ξ := by
    have h1 := (abs_le.mp hcos_b).2
    rw [hvk_ibp]
    have hdiv : (6 * (k : ℝ) - 20 * (k : ℝ)) / ξ ^ 2 ≤
        (6 * (k : ℝ) - ∫ t in (0 : ℝ)..1, h4f k t * Real.cos (ξ * t)) / ξ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have h6_20 : (6 * (k : ℝ) - 20 * (k : ℝ)) / ξ ^ 2 = -(14 * (k : ℝ) / ξ ^ 2) := by ring
    linarith [hdiv, h6_20]
  have hdec : 14 * (k : ℝ) / ξ ^ 2 ≤ 14 * 19 / (19 + 19 / 10) ^ 2 := by
    have h1 : 14 * (k : ℝ) / ξ ^ 2 ≤ 14 * (k : ℝ) / ((k : ℝ) + 19 / 10) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hξ_ge_k19 2)
    have h2 : 14 * (k : ℝ) / ((k : ℝ) + 19 / 10) ^ 2 ≤ 14 * 19 / (19 + 19 / 10) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 h2
  have hvk_num : 37 / 100 ≤ c * (ξ ^ 2 * vk k ξ) := by
    have hvk38 : 387 / 1000 ≤ ξ ^ 2 * vk k ξ := by linarith
    calc (37 / 100 : ℝ) ≤ (30 / 31) * (387 / 1000) := by norm_num
      _ ≤ c * (ξ ^ 2 * vk k ξ) := mul_le_mul hc0 hvk38 (by norm_num) (by linarith)
  have h_prod_pos : 0 ≤ ξ ^ 2 * (Ak k ξ + c * vk k ξ) := by
    have heq : ξ ^ 2 * (Ak k ξ + c * vk k ξ) = ξ ^ 2 * Ak k ξ + c * (ξ ^ 2 * vk k ξ) := by ring
    rw [heq]
    nlinarith [hAk_le, hvk_num]
  exact nonneg_of_mul_nonneg_right h_prod_pos (sq_pos_of_pos hξ_pos)

/-! ## Section F: Regime 3B (Exact List Int Polynomial Check for k = 2..18) -/

def pAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: pAdd xs ys

def pNeg : List ℤ → List ℤ := List.map (- ·)

def pSub (a b : List ℤ) : List ℤ := pAdd a (pNeg b)

def pScale (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)

def pMulX (a : List ℤ) : List ℤ := 0 :: a

def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => pAdd (pScale a bs) (pMulX (pMul as bs))

def pShift (p : List ℤ) (u0 : ℤ) : List ℤ :=
  p.foldr (fun a acc => pAdd [a] (pMul [u0, 1] acc)) []

def pAllNonneg : List ℤ → Bool
  | [] => true
  | a :: as => decide (0 ≤ a) && pAllNonneg as

def pPowX : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => 0 :: pPowX n

def polyRecA : ℕ → List ℤ × List ℤ
  | 0 => ([0], [1])
  | 1 => ([0, -2], [2])
  | n + 2 =>
    let k : ℤ := (n : ℤ) + 2
    let c1 : ℤ := 2 * k * (2 * k - 1)
    let c2 : ℤ := 4 * k * (k - 1)
    let (q1, r1) := polyRecA (n + 1)
    let (q0, r0) := polyRecA n
    (pSub (pScale c1 q1) (pScale c2 (pMulX q0)),
     pSub (pScale c1 r1) (pScale c2 (pMulX r0)))

def polyRecV : ℕ → List ℤ × List ℤ × List ℤ
  | 0 => ([1], [-1], [-1])
  | 1 => ([6, 1], [-6, 2], [-6])
  | n + 2 =>
    let k : ℤ := (n : ℤ) + 2
    let c1 : ℤ := 2 * k * (2 * k + 1)
    let c2 : ℤ := 4 * k * (k - 1)
    let (p1, q1, r1) := polyRecV (n + 1)
    let (p0, q0, r0) := polyRecV n
    (pAdd (pPowX (n + 2)) (pSub (pScale c1 p1) (pScale c2 (pMulX p0))),
     pSub (pScale c1 q1) (pScale c2 (pMulX q0)),
     pSub (pScale c1 r1) (pScale c2 (pMulX r0)))

def checkOne (k : ℕ) (cNum : ℤ) : Bool :=
  let (qa, ra) := polyRecA k
  let (pv, qv, rv) := polyRecV k
  let P := pScale cNum pv
  let Q := pAdd (pScale 31 qa) (pScale cNum qv)
  let R := pAdd (pScale 31 ra) (pScale cNum rv)
  let D := pSub (pSub (pMul P P) (pMul Q Q)) (pMulX (pMul R R))
  let u0 : ℤ := (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2
  pAllNonneg (pShift P u0) && pAllNonneg (pShift D u0)

noncomputable def pEval (p : List ℤ) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: rest => (a : ℝ) + x * pEval rest x

lemma pEval_nil (x : ℝ) : pEval [] x = 0 := rfl
lemma pEval_cons (a : ℤ) (rest : List ℤ) (x : ℝ) :
    pEval (a :: rest) x = (a : ℝ) + x * pEval rest x := rfl

lemma pEval_add (a b : List ℤ) (x : ℝ) : pEval (pAdd a b) x = pEval a x + pEval b x := by
  induction a generalizing b with
  | nil => simp [pAdd, pEval]
  | cons a as ih =>
    cases b with
    | nil => simp [pAdd, pEval]
    | cons b bs =>
      simp only [pAdd, pEval_cons, ih]
      push_cast; ring

lemma pEval_neg (a : List ℤ) (x : ℝ) : pEval (pNeg a) x = -pEval a x := by
  induction a with
  | nil => simp [pNeg, pEval]
  | cons a as ih =>
      simp only [pNeg, List.map_cons]
      rw [pEval_cons, pEval_cons, show List.map (- ·) as = pNeg as from rfl, ih]
      push_cast; ring

lemma pEval_sub (a b : List ℤ) (x : ℝ) : pEval (pSub a b) x = pEval a x - pEval b x := by
  simp [pSub, pEval_add, pEval_neg, sub_eq_add_neg]

lemma pEval_scale (c : ℤ) (a : List ℤ) (x : ℝ) : pEval (pScale c a) x = (c : ℝ) * pEval a x := by
  induction a with
  | nil => simp [pScale, pEval]
  | cons a as ih =>
      simp only [pScale, List.map_cons]
      rw [pEval_cons, pEval_cons, show List.map (c * ·) as = pScale c as from rfl, ih]
      push_cast; ring

lemma pEval_mulX (a : List ℤ) (x : ℝ) : pEval (pMulX a) x = x * pEval a x := by
  simp [pMulX, pEval_cons]

lemma pEval_mul (a b : List ℤ) (x : ℝ) : pEval (pMul a b) x = pEval a x * pEval b x := by
  induction a with
  | nil => simp [pMul, pEval]
  | cons a as ih =>
    simp only [pMul, pEval_add, pEval_scale, pEval_mulX, ih, pEval_cons]
    ring

lemma pEval_powX (n : ℕ) (x : ℝ) : pEval (pPowX n) x = x ^ n := by
  induction n with
  | zero => simp [pPowX, pEval]
  | succ n ih => simp only [pPowX, pEval_cons, ih, Int.cast_zero, zero_add, pow_succ']

lemma pEval_shift (p : List ℤ) (u0 : ℤ) (s : ℝ) :
    pEval (pShift p u0) s = pEval p ((u0 : ℝ) + s) := by
  induction p with
  | nil => simp [pShift, pEval]
  | cons a as ih =>
    simp only [pShift, List.foldr_cons] at ih ⊢
    rw [pEval_add, pEval_mul]
    have h1 : pEval [a] s = (a : ℝ) := by simp [pEval]
    have h2 : pEval [u0, 1] s = (u0 : ℝ) + s := by simp [pEval]
    rw [h1, h2, ih, pEval_cons]

lemma pEval_nonneg_of_allNonneg {p : List ℤ} (hp : pAllNonneg p = true) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pEval p s := by
  induction p with
  | nil => simp [pEval]
  | cons a as ih =>
    simp only [pAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [pEval_cons]
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hp.1
    exact add_nonneg ha (mul_nonneg hs (ih hp.2))

lemma polyRecA_correct (k : ℕ) (ξ : ℝ) :
    ξ ^ (2 * k + 2) * Ak k ξ =
      pEval (polyRecA k).1 (ξ ^ 2) * Real.cos ξ + ξ * pEval (polyRecA k).2 (ξ ^ 2) * Real.sin ξ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [mul_zero, zero_add, polyRecA, pEval_cons, pEval_nil, Int.cast_zero, Int.cast_one,
        add_zero, zero_mul]
      rw [show ξ ^ 2 * Ak 0 ξ = ξ * (ξ * Ak 0 ξ) from by ring, Ak_zero]
      ring
    | 1 =>
      simp only [mul_one, Nat.reduceAdd, polyRecA, pEval_cons, pEval_nil, Int.cast_zero, Int.cast_neg,
        Int.cast_ofNat, mul_zero, add_zero, zero_add]
      rw [show ξ ^ 4 * Ak 1 ξ = ξ * (ξ ^ 3 * Ak 1 ξ) from by ring, Ak_one]
      ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hrec := Ak_two_step (n + 2) (by omega) ξ
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hrec
      have hmul : ξ ^ (2 * (n + 2) + 2) * Ak (n + 2) ξ = ξ ^ (2 * (n + 2)) * (ξ ^ 2 * Ak (n + 2) ξ) := by
        rw [pow_add]; ring
      rw [hmul, hrec]
      have h1 : ξ ^ (2 * (n + 2)) = ξ ^ (2 * (n + 1) + 2) := by ring_nf
      have h0' : ξ ^ (2 * (n + 1) + 2) = ξ ^ 2 * ξ ^ (2 * n + 2) := by rw [← pow_add]; ring_nf
      have hstep : ξ ^ (2 * (n + 2)) * (2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) - 1) * Ak (n + 1) ξ -
          4 * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * Ak n ξ) =
          (2 * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 2) - 1)) * (ξ ^ (2 * (n + 1) + 2) * Ak (n + 1) ξ) -
            (4 * ((n : ℝ) + 2) * (((n : ℝ) + 2) - 1)) * (ξ ^ 2 * (ξ ^ (2 * n + 2) * Ak n ξ)) := by
        rw [h1, h0']
        push_cast; ring
      rw [hstep, ih1, ih0]
      simp only [polyRecA, pEval_sub, pEval_scale, pEval_mulX]
      push_cast
      ring

lemma polyRecV_correct (k : ℕ) (ξ : ℝ) :
    ξ ^ (2 * k + 2) * vk k ξ =
      pEval (polyRecV k).1 (ξ ^ 2) +
        pEval (polyRecV k).2.1 (ξ ^ 2) * Real.cos ξ +
        ξ * pEval (polyRecV k).2.2 (ξ ^ 2) * Real.sin ξ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [mul_zero, zero_add, polyRecV, pEval_cons, pEval_nil, Int.cast_one, Int.cast_neg,
        mul_zero, add_zero]
      rw [vk_zero]; ring
    | 1 =>
      simp only [mul_one, Nat.reduceAdd, polyRecV, pEval_cons, pEval_nil, Int.cast_ofNat, Int.cast_one,
        Int.cast_neg, mul_zero, add_zero, mul_one]
      rw [vk_one]; ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hrec := vk_two_step (n + 2) (by omega) ξ
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hrec
      have hmul : ξ ^ (2 * (n + 2) + 2) * vk (n + 2) ξ = ξ ^ (2 * (n + 2)) * (ξ ^ 2 * vk (n + 2) ξ) := by
        rw [pow_add]; ring
      rw [hmul, hrec]
      have h1 : ξ ^ (2 * (n + 2)) = ξ ^ (2 * (n + 1) + 2) := by ring_nf
      have h0' : ξ ^ (2 * (n + 1) + 2) = ξ ^ 2 * ξ ^ (2 * n + 2) := by rw [← pow_add]; ring_nf
      have hpow : (ξ ^ 2) ^ (n + 2) = ξ ^ (2 * (n + 2)) := by rw [← pow_mul]
      have hstep : ξ ^ (2 * (n + 2)) * (1 + 2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) + 1) * vk (n + 1) ξ -
          4 * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * vk n ξ) =
          (ξ ^ 2) ^ (n + 2) +
            (2 * ((n : ℝ) + 2) * (2 * ((n : ℝ) + 2) + 1)) * (ξ ^ (2 * (n + 1) + 2) * vk (n + 1) ξ) -
            (4 * ((n : ℝ) + 2) * (((n : ℝ) + 2) - 1)) * (ξ ^ 2 * (ξ ^ (2 * n + 2) * vk n ξ)) := by
        rw [hpow, h1, h0']
        push_cast; ring
      rw [hstep, ih1, ih0]
      simp only [polyRecV, pEval_add, pEval_powX, pEval_sub, pEval_scale, pEval_mulX]
      push_cast
      ring

lemma regime3B_of_check (k : ℕ) (cNum : ℤ) (hc : checkOne k cNum = true)
    (ξ : ℝ) (hξ : 0 < ξ) (hu : ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) ≤ ξ ^ 2) :
    0 ≤ Ak k ξ + ((cNum : ℝ) / 31) * vk k ξ := by
  dsimp [checkOne] at hc
  simp only [Bool.and_eq_true] at hc
  set u0 : ℤ := (k : ℤ) ^ 2 + 4 * (k : ℤ) + 2
  set s : ℝ := ξ ^ 2 - (u0 : ℝ)
  have hs0 : 0 ≤ s := by
    dsimp [s, u0]; push_cast; linarith
  have hP_nn : 0 ≤ pEval (pScale cNum (polyRecV k).1) (ξ ^ 2) := by
    have h1 := pEval_nonneg_of_allNonneg hc.1 hs0
    rw [pEval_shift] at h1
    simpa [s] using h1
  have hD_nn : 0 ≤ pEval (pSub (pSub (pMul (pScale cNum (polyRecV k).1) (pScale cNum (polyRecV k).1))
      (pMul (pAdd (pScale 31 (polyRecA k).1) (pScale cNum (polyRecV k).2.1))
        (pAdd (pScale 31 (polyRecA k).1) (pScale cNum (polyRecV k).2.1))))
      (pMulX (pMul (pAdd (pScale 31 (polyRecA k).2) (pScale cNum (polyRecV k).2.2))
        (pAdd (pScale 31 (polyRecA k).2) (pScale cNum (polyRecV k).2.2))))) (ξ ^ 2) := by
    have h2 := pEval_nonneg_of_allNonneg hc.2 hs0
    rw [pEval_shift] at h2
    simpa [s] using h2
  set Pv := pEval (pScale cNum (polyRecV k).1) (ξ ^ 2)
  set Qv := pEval (pAdd (pScale 31 (polyRecA k).1) (pScale cNum (polyRecV k).2.1)) (ξ ^ 2)
  set Rv := pEval (pAdd (pScale 31 (polyRecA k).2) (pScale cNum (polyRecV k).2.2)) (ξ ^ 2)
  rw [pEval_sub, pEval_sub, pEval_mul, pEval_mul, pEval_mulX, pEval_mul] at hD_nn
  have hcs : (Qv * Real.cos ξ + ξ * Rv * Real.sin ξ) ^ 2 ≤ Pv ^ 2 := by
    have h1 : (Qv * Real.cos ξ + ξ * Rv * Real.sin ξ) ^ 2 ≤
        (Qv ^ 2 + ξ ^ 2 * Rv ^ 2) * (Real.cos ξ ^ 2 + Real.sin ξ ^ 2) := by
      nlinarith [sq_nonneg (Qv * Real.sin ξ - ξ * Rv * Real.cos ξ)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at h1
    linarith
  have hsum_nn : 0 ≤ Pv + Qv * Real.cos ξ + ξ * Rv * Real.sin ξ := by
    have h2 : -(Pv) ≤ Qv * Real.cos ξ + ξ * Rv * Real.sin ξ := by
      nlinarith [hcs, hP_nn]
    linarith
  have h_id : 31 * ξ ^ (2 * k + 2) * (Ak k ξ + ((cNum : ℝ) / 31) * vk k ξ) =
      Pv + Qv * Real.cos ξ + ξ * Rv * Real.sin ξ := by
    have hA := polyRecA_correct k ξ
    have hV := polyRecV_correct k ξ
    dsimp [Pv, Qv, Rv]
    simp only [pEval_scale, pEval_add]
    linear_combination 31 * hA + (cNum : ℝ) * hV
  have hprod_nn : 0 ≤ 31 * ξ ^ (2 * k + 2) * (Ak k ξ + ((cNum : ℝ) / 31) * vk k ξ) := by
    rw [h_id]; exact hsum_nn
  exact nonneg_of_mul_nonneg_right hprod_nn (by positivity)

lemma check_2 : checkOne 2 30 = true ∧ checkOne 2 31 = true := by decide
lemma check_3 : checkOne 3 30 = true ∧ checkOne 3 31 = true := by decide
lemma check_4 : checkOne 4 30 = true ∧ checkOne 4 31 = true := by decide
lemma check_5 : checkOne 5 30 = true ∧ checkOne 5 31 = true := by decide
lemma check_6 : checkOne 6 30 = true ∧ checkOne 6 31 = true := by decide
lemma check_7 : checkOne 7 30 = true ∧ checkOne 7 31 = true := by decide
lemma check_8 : checkOne 8 30 = true ∧ checkOne 8 31 = true := by decide
lemma check_9 : checkOne 9 30 = true ∧ checkOne 9 31 = true := by decide
lemma check_10 : checkOne 10 30 = true ∧ checkOne 10 31 = true := by decide
lemma check_11 : checkOne 11 30 = true ∧ checkOne 11 31 = true := by decide
lemma check_12 : checkOne 12 30 = true ∧ checkOne 12 31 = true := by decide
lemma check_13 : checkOne 13 30 = true ∧ checkOne 13 31 = true := by decide
lemma check_14 : checkOne 14 30 = true ∧ checkOne 14 31 = true := by decide
lemma check_15 : checkOne 15 30 = true ∧ checkOne 15 31 = true := by decide
set_option maxRecDepth 2000 in
lemma check_16 : checkOne 16 30 = true ∧ checkOne 16 31 = true := by decide
set_option maxRecDepth 2000 in
lemma check_17 : checkOne 17 30 = true ∧ checkOne 17 31 = true := by decide
set_option maxRecDepth 2000 in
lemma check_18 : checkOne 18 30 = true ∧ checkOne 18 31 = true := by decide

lemma regime3B_all (k : ℕ) (hk2 : 2 ≤ k) (hk18 : k ≤ 18) (c : ℝ) (hc0 : 30 / 31 ≤ c) (hc1 : c ≤ 1)
    (ξ : ℝ) (hξ : 0 < ξ) (hu : ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) ≤ ξ ^ 2) :
    0 ≤ Ak k ξ + c * vk k ξ := by
  have hchk : checkOne k 30 = true ∧ checkOne k 31 = true := by
    interval_cases k
    · exact check_2
    · exact check_3
    · exact check_4
    · exact check_5
    · exact check_6
    · exact check_7
    · exact check_8
    · exact check_9
    · exact check_10
    · exact check_11
    · exact check_12
    · exact check_13
    · exact check_14
    · exact check_15
    · exact check_16
    · exact check_17
    · exact check_18
  have h30 := regime3B_of_check k 30 hchk.1 ξ hξ hu
  have h31 := regime3B_of_check k 31 hchk.2 ξ hξ hu
  norm_num at h30 h31
  have hcomb : Ak k ξ + c * vk k ξ =
      (31 * (1 - c)) * (Ak k ξ + (30 / 31) * vk k ξ) + (31 * c - 30) * (Ak k ξ + vk k ξ) := by ring
  rw [hcomb]
  have hw0 : 0 ≤ 31 * (1 - c) := by linarith
  have hw1 : 0 ≤ 31 * c - 30 := by linarith
  exact add_nonneg (mul_nonneg hw0 h30) (mul_nonneg hw1 h31)

lemma main_Ik_nonneg (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc0 : 30 / 31 ≤ c) (hc1 : c ≤ 1)
    (ξ : ℝ) (hξ : 0 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - c * t) * (1 - t ^ 2) ^ k * Real.cos (ξ * t) := by
  rw [Ik_eq_Ak_add_vk]
  rcases le_or_gt (ξ ^ 2) (4 * (k : ℝ) + 6) with h1 | h1
  · exact regime1_nonneg k c (by linarith) hc1 ξ h1
  · have hξ_pos : 0 < ξ := by
      by_contra hle; push Not at hle
      have : ξ = 0 := le_antisymm hle hξ
      subst this; nlinarith
    rcases le_or_gt 19 k with hk19 | hk18
    · have hξ_gt_sq0 : Real.sqrt (4 * (k : ℝ) + 6) ≤ ξ := by
        rw [Real.sqrt_le_left hξ]; exact h1.le
      rcases le_or_gt ξ (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) with h2 | h2
      · exact regime2_nonneg k (by omega) c (by linarith) ξ hξ_gt_sq0 h2
      · exact regime3A_nonneg k hk19 c hc0 ξ h2.le
    · rcases eq_or_lt_of_le hk with rfl | hk3
      · apply regime3B_all 2 (by norm_num) (by norm_num) c hc0 hc1 ξ hξ_pos
        norm_num at h1 ⊢; linarith
      · have hξ_gt_sq0 : Real.sqrt (4 * (k : ℝ) + 6) ≤ ξ := by
          rw [Real.sqrt_le_left hξ]; exact h1.le
        rcases le_or_gt ξ (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) with h2 | h2
        · exact regime2_nonneg k hk3 c (by linarith) ξ hξ_gt_sq0 h2
        · apply regime3B_all k hk (by omega) c hc0 hc1 ξ hξ_pos
          have h_u0_le : (k : ℝ) ^ 2 + 4 * (k : ℝ) + 2 ≤ (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) ^ 2 := by
            have hsq : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) := Real.sq_sqrt (by positivity)
            have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            have hrt : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := by
              rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
            nlinarith
          have h_sq_le : (Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2) ^ 2 ≤ ξ ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2.le 2
          linarith

set_option maxHeartbeats 1000000 in
lemma target_from_Ik (m : ℕ) (hm : 30 ≤ m) (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
        (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t) := by
  have hξ_nonneg : 0 ≤ |ξ| := abs_nonneg ξ
  have hcos_abs : ∀ t : ℝ, Real.cos (ξ * t) = Real.cos (|ξ| * t) := by
    intro t
    rcases le_total 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  simp_rw [hcos_abs]
  set c : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  have hc0 : 30 / 31 ≤ c := by
    have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show c = (m : ℝ) / ((m : ℝ) + 1) from rfl, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hc1 : c ≤ 1 := by
    rw [show c = (m : ℝ) / ((m : ℝ) + 1) from rfl, div_le_one (by positivity)]
    linarith
  let R1 : ℝ := Real.sqrt (1 + a ^ 2)
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (by positivity)
  let ρ : ℝ := 1 / (1 + a ^ 2)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos ha]
  let α : ℕ → ℝ := fun n => R1 * catCoeff n * ρ ^ n
  let β : ℕ → ℝ := fun n =>
    if n = 0 then 1 + a ^ 2 / (2 * (m : ℝ) * (1 + a ^ 2))
    else a ^ 2 / (2 * (m : ℝ) * (1 + a ^ 2)) * ρ ^ n
  have hα0 : ∀ n, 0 ≤ α n := fun n => mul_nonneg (mul_nonneg hR1_pos.le (catCoeff_nonneg n)) (by positivity)
  have hβ0 : ∀ n, 0 ≤ β n := by
    intro n; dsimp [β]; split_ifs <;> positivity
  have hα_sum : Summable α := by
    refine Summable.of_nonneg_of_le hα0 (fun n => ?_) ((summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left (R1 / 2))
    dsimp [α]
    have hc_le : catCoeff n ≤ 1 / 2 := catCoeff_le_half n
    calc R1 * catCoeff n * ρ ^ n ≤ R1 * (1 / 2) * ρ ^ n := by gcongr
      _ = R1 / 2 * ρ ^ n := by ring
  have hβ_sum : Summable β := by
    have hg : Summable (fun n => a ^ 2 / (2 * (m : ℝ) * (1 + a ^ 2)) * ρ ^ n) :=
      (summable_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left _
    refine (summable_nat_add_iff 1).mp ?_
    simpa [β] using (summable_nat_add_iff 1).mpr hg
  let cc : ℕ → ℝ := fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, α kl.1 * β kl.2
  have hcc0 : ∀ n, 0 ≤ cc n := fun n => Finset.sum_nonneg fun kl _ => mul_nonneg (hα0 _) (hβ0 _)
  have hcc_zero : cc 0 = 0 := by simp [cc, α, catCoeff]
  have hcc_sum : Summable cc :=
    summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_nonneg hα0 hβ0 hα_sum hβ_sum)
  let dd : ℕ → ℝ := fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, cc kl.1 * cc kl.2
  have hdd0 : ∀ k, 0 ≤ dd k := fun k => Finset.sum_nonneg fun kl _ => mul_nonneg (hcc0 _) (hcc0 _)
  have hdd_zero : dd 0 = 0 := by simp [dd, hcc_zero]
  have hdd_one : dd 1 = 0 := by
    simp [dd, Finset.Nat.antidiagonal_succ, hcc_zero]
  have hdd_sum : Summable dd :=
    summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_nonneg hcc0 hcc0 hcc_sum hcc_sum)
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun k => dd k * (1 - t ^ 2) ^ k)
        (((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
          (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2) := by
    intro t ht
    set x : ℝ := 1 - t ^ 2
    have hx0 : 0 ≤ x := by nlinarith [ht.1, ht.2]
    have hx1 : x ≤ 1 := by nlinarith [ht.1, ht.2]
    have hρx0 : 0 ≤ ρ * x := mul_nonneg hρ_pos.le hx0
    have hρx1 : ρ * x < 1 := by nlinarith [hρ_pos, hρ_lt1, hx0, hx1]
    have h1_sub_ρx : 1 - ρ * x = (a ^ 2 + t ^ 2) / (1 + a ^ 2) := by
      dsimp [ρ, x]
      have hpos : 1 + a ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hα_x : HasSum (fun n => α n * x ^ n) (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) := by
      have hs := (hasSum_one_sub_sqrt (ρ * x) hρx0 hρx1).mul_left R1
      have hval : R1 * (1 - Real.sqrt (1 - ρ * x)) = Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2) := by
        rw [h1_sub_ρx, Real.sqrt_div (by positivity), mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hR1_pos)]
      rw [hval] at hs
      refine hs.congr_fun fun n => ?_
      dsimp [α]
      rw [mul_pow]; ring
    have hβ_x : HasSum (fun n => β n * x ^ n) (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) := by
      have hg := (hasSum_geometric_of_lt_one hρx0 hρx1).mul_left (a ^ 2 / (2 * (m : ℝ) * (1 + a ^ 2)))
      have hsum_val : a ^ 2 / (2 * (m : ℝ) * (1 + a ^ 2)) * (1 - ρ * x)⁻¹ =
          a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)) := by
        rw [h1_sub_ρx]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have ha0 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
        have h1a0 : 1 + a ^ 2 ≠ 0 := by positivity
        field_simp
      rw [hsum_val] at hg
      have hg1 := (hasSum_ite_eq 0 (1 : ℝ)).add hg
      refine hg1.congr_fun fun n => ?_
      rcases n with _ | n
      · simp [β]
      · simp [β, mul_pow]; ring
    have hαx_nn : ∀ n, 0 ≤ α n * x ^ n := fun n => mul_nonneg (hα0 n) (pow_nonneg hx0 n)
    have hβx_nn : ∀ n, 0 ≤ β n * x ^ n := fun n => mul_nonneg (hβ0 n) (pow_nonneg hx0 n)
    have hcc_x : HasSum (fun n => cc n * x ^ n)
        ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
          (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) := by
      have hprod := hα_x.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hβ_x.summable
        (summable_mul_of_nonneg hαx_nn hβx_nn hα_x.summable hβ_x.summable)
      rw [hα_x.tsum_eq, hβ_x.tsum_eq] at hprod
      have hs := (summable_sum_mul_antidiagonal_of_summable_mul
        (summable_mul_of_nonneg hαx_nn hβx_nn hα_x.summable hβ_x.summable)).hasSum
      rw [← hprod] at hs
      refine hs.congr_fun fun n => ?_
      dsimp [cc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      calc α kl.1 * β kl.2 * x ^ n = α kl.1 * β kl.2 * x ^ (kl.1 + kl.2) := by rw [hkl]
        _ = α kl.1 * β kl.2 * (x ^ kl.1 * x ^ kl.2) := by rw [pow_add]
        _ = α kl.1 * x ^ kl.1 * (β kl.2 * x ^ kl.2) := by ring
    have hccx_nn : ∀ n, 0 ≤ cc n * x ^ n := fun n => mul_nonneg (hcc0 n) (pow_nonneg hx0 n)
    have hprod2 := hcc_x.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hcc_x.summable
      (summable_mul_of_nonneg hccx_nn hccx_nn hcc_x.summable hcc_x.summable)
    rw [hcc_x.tsum_eq, ← sq] at hprod2
    have hs2 := (summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_nonneg hccx_nn hccx_nn hcc_x.summable hcc_x.summable)).hasSum
    rw [← hprod2] at hs2
    refine hs2.congr_fun fun k => ?_
    dsimp [dd]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    calc cc kl.1 * cc kl.2 * x ^ k = cc kl.1 * cc kl.2 * x ^ (kl.1 + kl.2) := by rw [hkl]
      _ = cc kl.1 * cc kl.2 * (x ^ kl.1 * x ^ kl.2) := by rw [pow_add]
      _ = cc kl.1 * x ^ kl.1 * (cc kl.2 * x ^ kl.2) := by ring
  let F : ℕ → ℝ → ℝ := fun k t => (1 - c * t) * (dd k * (1 - t ^ 2) ^ k) * Real.cos (|ξ| * t)
  let f : ℝ → ℝ := fun t => (1 - c * t) *
    ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) *
      (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
      Real.cos (|ξ| * t)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioc 0 1)) := by
    intro k
    have hcF : Continuous (F k) := by fun_prop
    exact hcF.aestronglyMeasurable
  have h_swap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := F) (f := f) (bound := fun k _ => dd k)
    (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hF_meas)
    (by
      intro k
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |1 - c * t| ≤ 1 := by
        have : 0 ≤ 1 - c * t := by nlinarith
        have : 1 - c * t ≤ 1 := by nlinarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |dd k * (1 - t ^ 2) ^ k| ≤ dd k := by
        have hx0 : 0 ≤ (1 - t ^ 2) ^ k := pow_nonneg (by nlinarith) k
        have hx1 : (1 - t ^ 2) ^ k ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
        rw [abs_of_nonneg (mul_nonneg (hdd0 k) hx0)]
        exact mul_le_of_le_one_right (hdd0 k) hx1
      have h3 : |Real.cos (|ξ| * t)| ≤ 1 := Real.abs_cos_le_one _
      calc |1 - c * t| * |dd k * (1 - t ^ 2) ^ k| * |Real.cos (|ξ| * t)|
          ≤ 1 * dd k * 1 := by gcongr; exact mul_nonneg (by norm_num) (hdd0 k)
        _ = dd k := by ring)
    (by filter_upwards with t _; exact hdd_sum)
    (continuous_const.intervalIntegrable 0 1)
    (by
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpt_t := h_pt t ⟨ht.1.le, ht.2⟩
      exact (hpt_t.mul_left (1 - c * t)).mul_right (Real.cos (|ξ| * t)) |>.congr_fun
        (fun k => by dsimp [F]))
  have hterm_nn : ∀ k, 0 ≤ ∫ t in (0 : ℝ)..1, F k t := by
    intro k
    have heq : (∫ t in (0 : ℝ)..1, F k t) = dd k * ∫ t in (0 : ℝ)..1, (1 - c * t) * (1 - t ^ 2) ^ k * Real.cos (|ξ| * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [F]; ring
    rw [heq]
    rcases lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp [hdd_zero]
      · simp [hdd_one]
    · exact mul_nonneg (hdd0 k) (main_Ik_nonneg k hk2 c hc0 hc1 |ξ| hξ_nonneg)
  exact h_swap.nonneg hterm_nn

end H1Proof

theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1.H1 := by
  intro m hm a ha _ ξ
  exact H1Proof.target_from_Ik m hm a ha ξ
