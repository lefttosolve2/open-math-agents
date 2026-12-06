import OMAStatements.S_mo_464624
import Mathlib

/-!
# Mixed integral moments of the entropy kernel

Proves `OMA.S_mo_464624.main`:
1. Shows `kernel` is continuous on `ℝ` (via `Real.continuous_mul_log`) and bounded by `1` on `[0, 1]`.
2. Uses substitution `u = x * y` and Fubini on `(0, 1] × (0, 1]` to express `mixed p q` for `q < p`
   as `divided p q`, extending to all `p ≠ q` by symmetry (`mixed_symm`, `divided_symm`).
3. Expresses `difference (fun i => divided (p + 1 + i) p) j k` as a 2D integral over
   `0 < u ≤ x ≤ 1` of `u^p * kernel u * x^k * (1 - x)^j`, and `mixed p p` as the 2D integral of
   `u^p * kernel u * x⁻¹`.
4. Exchanges summation and integration via `hasSum_integral_of_summable_integral_norm` using the
   geometric series `∑' j, (1 - x)^j = x⁻¹` and uniform domination by `x * (1 - x)^j`.
-/

open OMA.S_mo_464624

namespace OMA.P_mo_464624

open MeasureTheory Set Filter

private lemma continuous_kernel : Continuous kernel := by
  unfold kernel
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

private lemma abs_kernel_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |kernel x| ≤ 1 := by
  unfold kernel
  have hmul_log_nonpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * Real.log t ≤ 0 := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1)
  have hexp_arg : x * Real.log x + (1 - x) * Real.log (1 - x) ≤ 0 :=
    add_nonpos (hmul_log_nonpos x hx0 hx1)
      (hmul_log_nonpos (1 - x) (by linarith) (by linarith))
  have hexp_pos : 0 < Real.exp (x * Real.log x + (1 - x) * Real.log (1 - x)) := Real.exp_pos _
  have hexp_le : Real.exp (x * Real.log x + (1 - x) * Real.log (1 - x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_arg
  rw [abs_mul, abs_of_pos hexp_pos]
  calc
    |Real.sin (Real.pi * x)| * Real.exp (x * Real.log x + (1 - x) * Real.log (1 - x))
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) hexp_le hexp_pos.le zero_le_one
    _ = 1 := one_mul 1

private lemma integrableOn_Ioc_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioc (0 : ℝ) 1) :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma moment_eq_setIntegral (p : ℕ) :
    moment p = ∫ x in Ioc (0 : ℝ) 1, x ^ p * kernel x := by
  unfold moment
  exact intervalIntegral.integral_of_le (by norm_num)

private lemma divided_symm (p q : ℕ) : divided p q = divided q p := by
  unfold divided
  have h : (moment q - moment p) / ((p : ℝ) - q) =
      (-(moment p - moment q)) / (-((q : ℝ) - p)) := by ring
  rw [h, neg_div_neg_eq]

private lemma prod_Ioc01_measure_eq :
    (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) =
      volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
  Measure.prod_restrict _ _

private lemma finiteMeasure_Ioc01_prod :
    IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
  have hlt : volume (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  exact ⟨by simpa using hlt⟩

private lemma integrable_mixed_prod (p q : ℕ) :
    Integrable (fun z : ℝ × ℝ => z.1 ^ p * z.2 ^ q * kernel (z.1 * z.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  rw [prod_Ioc01_measure_eq]
  have hcont : Continuous (fun z : ℝ × ℝ => z.1 ^ p * z.2 ^ q * kernel (z.1 * z.2)) :=
    ((continuous_fst.pow p).mul (continuous_snd.pow q)).mul
      (continuous_kernel.comp (continuous_fst.mul continuous_snd))
  exact (hcont.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma mixed_symm (p q : ℕ) : mixed p q = mixed q p := by
  have hconv : ∀ a b : ℕ,
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x ^ a * y ^ b * kernel (x * y)) =
        ∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc (0 : ℝ) 1, x ^ a * y ^ b * kernel (x * y) := by
    intro a b
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x _
    dsimp only
    rw [intervalIntegral.integral_of_le (by norm_num)]
  unfold mixed
  rw [hconv p q, hconv q p, integral_integral_swap (integrable_mixed_prod p q)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro y _
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x _
  simp only [mul_comm, mul_assoc]

private lemma inner_subst_interval {q : ℕ} {x : ℝ} (hx : 0 < x) :
    (∫ y in (0 : ℝ)..1, (x * y) ^ q * kernel (x * y)) =
      x⁻¹ * ∫ u in (0 : ℝ)..x, u ^ q * kernel u := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun u => u ^ q * kernel u) hx.ne' (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  exact h

private lemma integral_Ioc_le_eq_interval (g : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ u in (0 : ℝ)..x, g u) = ∫ u in Ioc (0 : ℝ) 1, if u ≤ x then g u else 0 := by
  rw [intervalIntegral.integral_of_le hx0]
  have hset : Ioc (0 : ℝ) x = Ioc (0 : ℝ) 1 ∩ Iic x := by
    ext u
    simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    constructor
    · intro h; exact ⟨⟨h.1, h.2.trans hx1⟩, h.2⟩
    · intro h; exact ⟨h.1.1, h.2⟩
  rw [hset, ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro u _
  by_cases hu : u ≤ x <;> simp [indicator, hu]

private lemma integrable_weighted_indicator {w : ℝ → ℝ} (hw : Continuous w) (q : ℕ) :
    Integrable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then w z.1 * (z.2 ^ q * kernel z.2) else 0)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  rw [prod_Ioc01_measure_eq]
  have hcont : Continuous (fun z : ℝ × ℝ => w z.1 * (z.2 ^ q * kernel z.2)) :=
    (hw.comp continuous_fst).mul ((continuous_snd.pow q).mul (continuous_kernel.comp continuous_snd))
  have hint : Integrable (fun z : ℝ × ℝ => w z.1 * (z.2 ^ q * kernel z.2))
      (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine hint.mono ?_ ?_
  · exact Measurable.aestronglyMeasurable
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        hcont.measurable measurable_const)
  · filter_upwards with z
    by_cases hz : z.2 ≤ z.1
    · simp [hz]
    · simp only [hz, ↓reduceIte, norm_zero]
      positivity

private lemma mixed_of_gt_prod {p q : ℕ} (hq : q < p) :
    mixed p q = ∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      if z.2 ≤ z.1 then z.1 ^ (p - q - 1) * (z.2 ^ q * kernel z.2) else 0 := by
  let m := p - q - 1
  have hm_eq : p = q + m + 1 := by omega
  have h1 : mixed p q =
      ∫ x in Ioc (0 : ℝ) 1, ∫ u in Ioc (0 : ℝ) 1,
        if u ≤ x then x ^ m * (u ^ q * kernel u) else 0 := by
    unfold mixed
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    dsimp only
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hsub : (∫ y in (0 : ℝ)..1, x ^ p * y ^ q * kernel (x * y)) =
        x ^ m * x * ∫ y in (0 : ℝ)..1, (x * y) ^ q * kernel (x * y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      intro y _
      rw [hm_eq]
      ring
    rw [hsub, inner_subst_interval hx0]
    have hxmul : x ^ m * x * (x⁻¹ * ∫ u in (0 : ℝ)..x, u ^ q * kernel u) =
        x ^ m * ∫ u in (0 : ℝ)..x, u ^ q * kernel u := by
      field_simp [hx0.ne']
    rw [hxmul, integral_Ioc_le_eq_interval (fun u => u ^ q * kernel u) hx0.le hx1,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro u _
    by_cases hu : u ≤ x <;> simp [hu]
  rw [h1, ← prod_Ioc01_measure_eq]
  exact (integral_prod (fun z : ℝ × ℝ => if z.2 ≤ z.1 then z.1 ^ m * (z.2 ^ q * kernel z.2) else 0)
    (integrable_weighted_indicator (continuous_pow m) q)).symm

private lemma mixed_of_gt_eq_divided {p q : ℕ} (hq : q < p) :
    mixed p q = divided p q := by
  let m := p - q - 1
  rw [mixed_of_gt_prod hq, ← prod_Ioc01_measure_eq,
    integral_prod _ (integrable_weighted_indicator (continuous_pow m) q),
    integral_integral_swap (integrable_weighted_indicator (continuous_pow m) q)]
  have hinner : (∫ y in Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 1,
        if y ≤ x then x ^ m * (y ^ q * kernel y) else 0) =
      ∫ u in Ioc (0 : ℝ) 1, (u ^ q * kernel u - u ^ p * kernel u) / ((p : ℝ) - q) := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro u hu
    dsimp only
    have h3 : (∫ x in Ioc (0 : ℝ) 1, if u ≤ x then x ^ m * (u ^ q * kernel u) else 0) =
        u ^ q * kernel u * ∫ x in Ioc (0 : ℝ) 1, if u ≤ x then x ^ m else 0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro x _
      by_cases hux : u ≤ x
      · simp [hux]
        ring
      · simp [hux]
    rw [h3]
    have hset : Ioc (0 : ℝ) 1 ∩ Ici u = Icc u 1 := by
      ext x
      simp only [mem_Ioc, mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨hu.1.trans_le h.1, h.2⟩, h.1⟩
    have h4 : (∫ x in Ioc (0 : ℝ) 1, if u ≤ x then x ^ m else 0) = ∫ x in u..1, x ^ m := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun x _ => by
          change (if u ≤ x then x ^ m else 0) = (Ici u).indicator (fun x => x ^ m) x
          by_cases h : u ≤ x <;> simp [indicator, h])]
      rw [setIntegral_indicator measurableSet_Ici, hset,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
    rw [h4, integral_pow]
    have hm : ((m : ℕ) : ℝ) + 1 = (p : ℝ) - q := by
      have hcast : ((p - q - 1 : ℕ) : ℝ) = (p : ℝ) - q - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p - q), Nat.cast_sub (by omega : q ≤ p)]
        push_cast
        ring
      change ((p - q - 1 : ℕ) : ℝ) + 1 = _
      linarith
    have hp_eq : q + (m + 1) = p := by omega
    rw [one_pow, hm]
    have hsub : u ^ q * kernel u * ((1 - u ^ (m + 1)) / ((p : ℝ) - q)) =
        (u ^ q * kernel u - u ^ (q + (m + 1)) * kernel u) / ((p : ℝ) - q) := by
      rw [pow_add]
      ring
    rw [hsub, hp_eq]
  have hint_fn : ∀ r : ℕ, IntegrableOn (fun u : ℝ => u ^ r * kernel u) (Ioc (0 : ℝ) 1) :=
    fun r => integrableOn_Ioc_continuous ((continuous_pow r).mul continuous_kernel)
  rw [hinner, integral_div, integral_sub (hint_fn q) (hint_fn p),
    ← moment_eq_setIntegral q, ← moment_eq_setIntegral p]
  rfl

private lemma difference_divided (p j k : ℕ) :
    difference (fun i => divided (p + 1 + i) p) j k =
      ∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
        if z.2 ≤ z.1 then z.1 ^ k * (1 - z.1) ^ j * (z.2 ^ p * kernel z.2) else 0 := by
  induction j generalizing k with
  | zero =>
    change divided (p + 1 + k) p = _
    have hlt : p < p + 1 + k := by omega
    rw [← mixed_of_gt_eq_divided hlt, mixed_of_gt_prod hlt]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    intro z _
    have hidx : p + 1 + k - p - 1 = k := by omega
    rw [hidx]
    simp [pow_zero, mul_one]
  | succ j ih =>
    change difference (fun i => divided (p + 1 + i) p) j k -
      difference (fun i => divided (p + 1 + i) p) j (k + 1) = _
    rw [ih k, ih (k + 1)]
    have hint : ∀ m : ℕ, Integrable
        (fun z : ℝ × ℝ => if z.2 ≤ z.1 then z.1 ^ m * (1 - z.1) ^ j * (z.2 ^ p * kernel z.2) else 0)
        (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
      intro m
      rw [← prod_Ioc01_measure_eq]
      exact integrable_weighted_indicator
        ((continuous_pow m).mul ((continuous_const.sub continuous_id).pow j)) p
    rw [← integral_sub (hint k) (hint (k + 1))]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    intro z _
    by_cases hz : z.2 ≤ z.1
    · simp only [hz, ↓reduceIte]
      ring
    · simp [hz]

private noncomputable def limitIntegrand (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  if z.2 ≤ z.1 then z.1⁻¹ * (z.2 ^ p * kernel z.2) else 0

private lemma integrable_limitIntegrand {p : ℕ} (hp : 0 < p) :
    Integrable (limitIntegrand p) (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
    finiteMeasure_Ioc01_prod
  have hm : Measurable (limitIntegrand p) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_inv.comp measurable_fst).mul
        ((measurable_snd.pow_const p).mul (continuous_kernel.measurable.comp measurable_snd)))
      measurable_const
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  rcases hz with ⟨⟨hz1_pos, hz1_le⟩, ⟨hz2_pos, hz2_le⟩⟩
  unfold limitIntegrand
  by_cases hle : z.2 ≤ z.1
  · simp only [hle, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv]
    have hk : |kernel z.2| ≤ 1 := abs_kernel_le_one hz2_pos.le hz2_le
    have hpow : |z.2 ^ p| ≤ z.2 := by
      rw [abs_of_nonneg (pow_nonneg hz2_pos.le p)]
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, pow_succ]
      have hle1 : z.2 ^ (p - 1) ≤ 1 := pow_le_one₀ hz2_pos.le hz2_le
      nlinarith
    have hinv : |z.1|⁻¹ = z.1⁻¹ := by rw [abs_of_pos hz1_pos]
    rw [hinv]
    have h1 : z.1⁻¹ * (|z.2 ^ p| * |kernel z.2|) ≤ z.1⁻¹ * (z.2 * 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hz1_pos.le)
      exact mul_le_mul hpow hk (abs_nonneg _) hz2_pos.le
    have h2 : z.1⁻¹ * (z.2 * 1) ≤ z.1⁻¹ * z.1 := by nlinarith [inv_nonneg.mpr hz1_pos.le]
    have h3 : z.1⁻¹ * z.1 = 1 := inv_mul_cancel₀ hz1_pos.ne'
    linarith
  · simp [hle]

private lemma mixed_diag_eq_prod {p : ℕ} (hp : 0 < p) :
    mixed p p = ∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, limitIntegrand p z := by
  have h1 : mixed p p =
      ∫ x in Ioc (0 : ℝ) 1, ∫ u in Ioc (0 : ℝ) 1, limitIntegrand p (x, u) := by
    unfold mixed
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    dsimp only
    have hsub : (∫ y in (0 : ℝ)..1, x ^ p * y ^ p * kernel (x * y)) =
        ∫ y in (0 : ℝ)..1, (x * y) ^ p * kernel (x * y) := by
      refine intervalIntegral.integral_congr ?_
      intro y _
      ring
    rw [hsub, inner_subst_interval hx.1,
      integral_Ioc_le_eq_interval (fun u => u ^ p * kernel u) hx.1.le hx.2,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro u _
    unfold limitIntegrand
    by_cases hux : u ≤ x <;> simp [hux]
  rw [h1, ← prod_Ioc01_measure_eq]
  have hint : Integrable (limitIntegrand p)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [prod_Ioc01_measure_eq]
    exact integrable_limitIntegrand hp
  exact (integral_prod (limitIntegrand p) hint).symm

private lemma summable_telescoping :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  refine summable_of_sum_range_le (c := 1) ?_ ?_
  · intro j
    have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (j : ℝ) + 1 ≤ (j : ℝ) + 2 := by linarith
    have hdiv := one_div_le_one_div_of_le h1 h2
    linarith
  · intro N
    have hsum : ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      have hcongr : ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
          ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hcongr, Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) N]
      simp
    rw [hsum]
    have hnonneg : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

private lemma integral_one_sub_pow (j : ℕ) :
    (∫ z in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, z.1 * (1 - z.1) ^ j) =
      1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
  have hcont : Continuous (fun z : ℝ × ℝ => z.1 * (1 - z.1) ^ j) :=
    continuous_fst.mul ((continuous_const.sub continuous_fst).pow j)
  have hint : Integrable (fun z : ℝ × ℝ => z.1 * (1 - z.1) ^ j)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [prod_Ioc01_measure_eq]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← prod_Ioc01_measure_eq, integral_prod _ hint]
  have hconst : ∀ x ∈ Ioc (0 : ℝ) 1, (∫ _y in Ioc (0 : ℝ) 1, x * (1 - x) ^ j) = x * (1 - x) ^ j := by
    intro x _
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, smul_eq_mul]
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioc hconst, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcomp : (∫ x in (0 : ℝ)..1, x * (1 - x) ^ j) = ∫ t in (0 : ℝ)..1, (1 - t) * t ^ j := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => x * (1 - x) ^ j) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at h
    exact h.symm
  rw [hcomp]
  have hsub : (∫ t in (0 : ℝ)..1, (1 - t) * t ^ j) =
      ∫ t in (0 : ℝ)..1, (t ^ j - t ^ (j + 1)) := by
    refine intervalIntegral.integral_congr ?_
    intro t _
    ring
  rw [hsub, intervalIntegral.integral_sub
      ((continuous_pow j).intervalIntegrable 0 1)
      ((continuous_pow (j + 1)).intervalIntegrable 0 1),
    integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero j), zero_pow (Nat.succ_ne_zero (j + 1)), sub_zero]
  push_cast
  ring

private lemma hasSum_mixed_diag {p : ℕ} (hp : 0 < p) :
    HasSum (fun j => difference (fun i => divided (p + 1 + i) p) j 0) (mixed p p) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
  let term : ℕ → ℝ × ℝ → ℝ := fun j z =>
    if z.2 ≤ z.1 then (1 - z.1) ^ j * (z.2 ^ p * kernel z.2) else 0
  have hdiff : ∀ j, difference (fun i => divided (p + 1 + i) p) j 0 = ∫ z, term j z ∂μ := by
    intro j
    rw [difference_divided p j 0]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    intro z _
    dsimp [term]
    by_cases hz : z.2 ≤ z.1 <;> simp [hz]
  simp_rw [hdiff]
  rw [mixed_diag_eq_prod hp]
  have hint_term : ∀ j, Integrable (term j) μ := by
    intro j
    change Integrable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then (1 - z.1) ^ j * (z.2 ^ p * kernel z.2) else 0)
      (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1))
    rw [← prod_Ioc01_measure_eq]
    exact integrable_weighted_indicator ((continuous_const.sub continuous_id).pow j) p
  have hsumm_norm : Summable (fun j => ∫ z, ‖term j z‖ ∂μ) := by
    have hle : ∀ j, ∫ z, ‖term j z‖ ∂μ ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
      intro j
      rw [← integral_one_sub_pow j]
      have hint_dom : Integrable (fun z : ℝ × ℝ => z.1 * (1 - z.1) ^ j) μ := by
        have hcont : Continuous (fun z : ℝ × ℝ => z.1 * (1 - z.1) ^ j) :=
          continuous_fst.mul ((continuous_const.sub continuous_fst).pow j)
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      refine integral_mono_ae (hint_term j).norm hint_dom ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      rcases hz with ⟨⟨hz1_pos, hz1_le⟩, ⟨hz2_pos, hz2_le⟩⟩
      dsimp [term]
      have h1z : 0 ≤ (1 - z.1) ^ j := pow_nonneg (by linarith) j
      by_cases hle_z : z.2 ≤ z.1
      · simp only [hle_z, ↓reduceIte, abs_mul]
        rw [abs_of_nonneg h1z, abs_of_nonneg (pow_nonneg hz2_pos.le p)]
        have hk : |kernel z.2| ≤ 1 := abs_kernel_le_one hz2_pos.le hz2_le
        have hz2p : z.2 ^ p ≤ z.2 := by
          have hp1 : p = (p - 1) + 1 := by omega
          rw [hp1, pow_succ]
          have hle1 : z.2 ^ (p - 1) ≤ 1 := pow_le_one₀ hz2_pos.le hz2_le
          nlinarith
        have hprod : z.2 ^ p * |kernel z.2| ≤ z.1 := calc
          z.2 ^ p * |kernel z.2| ≤ z.2 ^ p * 1 :=
            mul_le_mul_of_nonneg_left hk (pow_nonneg hz2_pos.le p)
          _ = z.2 ^ p := mul_one _
          _ ≤ z.2 := hz2p
          _ ≤ z.1 := hle_z
        calc
          (1 - z.1) ^ j * (z.2 ^ p * |kernel z.2|) ≤ (1 - z.1) ^ j * z.1 :=
            mul_le_mul_of_nonneg_left hprod h1z
          _ = z.1 * (1 - z.1) ^ j := mul_comm _ _
      · simpa [hle_z] using mul_nonneg hz1_pos.le h1z
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun z => norm_nonneg _) hle
      summable_telescoping
  have hsum_ae : ∀ᵐ z ∂μ, HasSum (fun j => term j z) (limitIntegrand p z) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    rcases hz with ⟨⟨hz1_pos, hz1_le⟩, _⟩
    dsimp [term]
    unfold limitIntegrand
    by_cases hle_z : z.2 ≤ z.1
    · simp only [hle_z, ↓reduceIte]
      have hgeom : HasSum (fun j => (1 - z.1) ^ j) (1 - (1 - z.1))⁻¹ :=
        hasSum_geometric_of_lt_one (by linarith) (by linarith)
      have hinv : (1 - (1 - z.1))⁻¹ = z.1⁻¹ := by ring_nf
      rw [hinv] at hgeom
      exact hgeom.mul_right (z.2 ^ p * kernel z.2)
    · simp [hle_z, hasSum_zero]
  have hmain := hasSum_integral_of_summable_integral_norm hint_term hsumm_norm
  have heq : (∫ z, ∑' j, term j z ∂μ) = ∫ z, limitIntegrand p z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hsum_ae] with z hz
    exact hz.tsum_eq
  rwa [heq] at hmain

end OMA.P_mo_464624

open OMA.S_mo_464624 OMA.P_mo_464624

theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  refine ⟨?_, ?_⟩
  · intro p q hp hq hpq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · rw [mixed_symm, divided_symm]
      exact mixed_of_gt_eq_divided hlt
    · exact mixed_of_gt_eq_divided hgt
  · intro p hp
    exact hasSum_mixed_diag hp
