import OMAStatements.S_mo_277035
import Mathlib

/-!
# Conditional Expected Area for Three Uniform Lengths in [1, n]

We prove `OMA.S_mo_277035.main`: for every `n : ℝ` with `1 ≤ n`,
`OMA.S_mo_277035.expected n = OMA.S_mo_277035.answer n`.

At `n = 1`, both sides equal `√3 / 4`. For `n > 1`:
1. `triangleMass n = massFormula n`: on `[1, n]^3`, failure of the strict triangle inequality
   partitions into three disjoint symmetric regions `{a + b ≤ c}`, `{b + c ≤ a}`, and
   `{c + a ≤ b}`, giving `(n - 1)^3 - (max 0 (n - 2))^3 / 2`.
2. `face n z = ∫ a in 1..n, ∫ b in 1..n, heron a b z` for `z ∈ [1, n]`: changing variables
   to `s = a + b` and `d = a - b` via Fubini and 1D affine substitutions evaluates the inner
   chord integral via `chordPrimitive`.
3. Radial scaling `H (1 / t) (n / t) = (t ^ 5)⁻¹ * H 1 n` differentiated at `t = 1` relates
   the triple integral to `3 * (n * face n n - face n 1) / 5`.
-/

namespace OMA.P_mo_277035

noncomputable section

open MeasureTheory intervalIntegral

private lemma heron_comm12 (a b c : ℝ) :
    OMA.S_mo_277035.heron a b c = OMA.S_mo_277035.heron b a c := by
  unfold OMA.S_mo_277035.heron
  congr 2
  ring

private lemma heron_comm23 (a b c : ℝ) :
    OMA.S_mo_277035.heron a b c = OMA.S_mo_277035.heron a c b := by
  unfold OMA.S_mo_277035.heron
  congr 2
  ring

private lemma heron_comm13 (a b c : ℝ) :
    OMA.S_mo_277035.heron a b c = OMA.S_mo_277035.heron c b a := by
  unfold OMA.S_mo_277035.heron
  congr 2
  ring

private lemma heron_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => OMA.S_mo_277035.heron p.1 p.2.1 p.2.2) := by
  unfold OMA.S_mo_277035.heron
  fun_prop

private lemma heron_nonneg (a b c : ℝ) : 0 ≤ OMA.S_mo_277035.heron a b c := by
  unfold OMA.S_mo_277035.heron
  positivity

private lemma heron_abs_bound {B a b c : ℝ} (hB : 0 ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    OMA.S_mo_277035.heron a b c ≤ 3 * B ^ 2 := by
  unfold OMA.S_mo_277035.heron
  have h1 : |(a + b + c)| ≤ 3 * B := by rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
  have h2 : |(-a + b + c)| ≤ 3 * B := by rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
  have h3 : |(a - b + c)| ≤ 3 * B := by rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
  have h4 : |(a + b - c)| ≤ 3 * B := by rw [abs_le] at ha hb hc ⊢; constructor <;> linarith
  have hprod : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) ≤ (12 * B ^ 2) ^ 2 := by
    have habs : |(a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)| ≤ (3 * B) ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul]
      have h12 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have h34 := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith [show (3 * B) * (3 * B) * ((3 * B) * (3 * B)) = (3 * B) ^ 4 by ring]
    nlinarith [(le_abs_self _).trans habs, show (3 * B) ^ 4 = 81 * B ^ 4 by ring,
      show (12 * B ^ 2) ^ 2 = 144 * B ^ 4 by ring, sq_nonneg (B ^ 2)]
  calc
    √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) / 4 ≤ √((12 * B ^ 2) ^ 2) / 4 := by
      gcongr
    _ = 3 * B ^ 2 := by rw [Real.sqrt_sq (by positivity)]; ring

private lemma heron_le_bound {B a b c : ℝ} (hB : 0 ≤ B)
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) (hc0 : 0 ≤ c) (hcB : c ≤ B) :
    OMA.S_mo_277035.heron a b c ≤ 3 * B ^ 2 := by
  unfold OMA.S_mo_277035.heron
  have h1 : |(a + b + c)| ≤ 3 * B := by rw [abs_le]; constructor <;> linarith
  have h2 : |(-a + b + c)| ≤ 3 * B := by rw [abs_le]; constructor <;> linarith
  have h3 : |(a - b + c)| ≤ 3 * B := by rw [abs_le]; constructor <;> linarith
  have h4 : |(a + b - c)| ≤ 3 * B := by rw [abs_le]; constructor <;> linarith
  have hprod : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) ≤ (12 * B ^ 2) ^ 2 := by
    have habs : |(a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)| ≤ (3 * B) ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul]
      have h12 : |(a + b + c)| * |(-a + b + c)| ≤ (3 * B) * (3 * B) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have h34 : |(a - b + c)| * |(a + b - c)| ≤ (3 * B) * (3 * B) :=
        mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
      linarith [show (3 * B) * (3 * B) * ((3 * B) * (3 * B)) = (3 * B) ^ 4 by ring]
    have hle1 : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) ≤ (3 * B) ^ 4 :=
      (le_abs_self _).trans habs
    nlinarith [show (3 * B) ^ 4 = 81 * B ^ 4 by ring, show (12 * B ^ 2) ^ 2 = 144 * B ^ 4 by ring,
      sq_nonneg (B ^ 2)]
  have hsqrt : √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) ≤ 12 * B ^ 2 := by
    calc
      √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) ≤ √((12 * B ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hprod
      _ = 12 * B ^ 2 := Real.sqrt_sq (by positivity)
  linarith

private lemma heron_smul {t : ℝ} (_ht : 0 ≤ t) (a b c : ℝ) :
    OMA.S_mo_277035.heron (t * a) (t * b) (t * c) = t ^ 2 * OMA.S_mo_277035.heron a b c := by
  unfold OMA.S_mo_277035.heron
  have hpoly :
      (t * a + t * b + t * c) * (-(t * a) + t * b + t * c) * (t * a - t * b + t * c) *
          (t * a + t * b - t * c) =
        t ^ 4 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by
    ring
  rw [hpoly, Real.sqrt_mul (by positivity)]
  have hsq : √(t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq]
  ring

private lemma continuous_intervalIntegral {x y : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z => ∫ v in x..y, F z v) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := |y - x| + 1
  have hL : 0 < L := by positivity
  let K : Set (ℝ × ℝ) := Set.Icc (z₀ - 1) (z₀ + 1) ×ˢ Set.uIcc x y
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have huc : UniformContinuousOn (Function.uncurry F) K :=
    hK.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / L) (div_pos hε hL)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun z hz => ?_⟩
  have hzz₀ : |z - z₀| < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hzz₀_d : |z - z₀| < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_mem : z ∈ Set.Icc (z₀ - 1) (z₀ + 1) := by
    rw [abs_lt] at hzz₀
    exact ⟨by linarith, by linarith⟩
  have hz₀_mem : z₀ ∈ Set.Icc (z₀ - 1) (z₀ + 1) := ⟨by linarith, by linarith⟩
  have hi1 : IntervalIntegrable (F z) volume x y :=
    Continuous.intervalIntegrable (hF.comp (continuous_const.prodMk continuous_id)) x y
  have hi2 : IntervalIntegrable (F z₀) volume x y :=
    Continuous.intervalIntegrable (hF.comp (continuous_const.prodMk continuous_id)) x y
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi2]
  have hbound : ‖∫ v in x..y, (F z v - F z₀ v)‖ ≤ (ε / L) * |y - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have hv' : v ∈ Set.uIcc x y := Set.uIoc_subset_uIcc hv
    have hp1 : (z, v) ∈ K := ⟨hz_mem, hv'⟩
    have hp2 : (z₀, v) ∈ K := ⟨hz₀_mem, hv'⟩
    have hdist : dist (z, v) (z₀, v) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hzz₀_d
    exact (hδ (z, v) hp1 (z₀, v) hp2 hdist).le
  have hlt : (ε / L) * |y - x| < ε := by
    have h1 : |y - x| < L := by dsimp [L]; linarith
    have hpos : 0 < ε / L := div_pos hε hL
    calc
      (ε / L) * |y - x| < (ε / L) * L := mul_lt_mul_of_pos_left h1 hpos
      _ = ε := div_mul_cancel₀ ε hL.ne'
  exact lt_of_le_of_lt hbound hlt

private lemma intervalIntegrable_of_measurable_bound {a b : ℝ} (C : ℝ) {f : ℝ → ℝ}
    (hm : Measurable f) (hb : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    rcases le_total a b with hab | hba
    · rw [Set.uIoc_of_le hab, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    · rw [Set.uIoc_of_ge hba, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with x hx
  exact hb x hx

private lemma interval_swap_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    (hb : ∃ C : ℝ, ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, ‖f x y‖ ≤ C) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := hb
  let f' : ℝ → ℝ → ℝ := fun x y => if x ∈ Set.Ioc a b ∧ y ∈ Set.Ioc c d then f x y else 0
  have hm' : Measurable (Function.uncurry f') :=
    hm.ite ((measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_snd))
      measurable_const
  have hint' : Integrable (Function.uncurry f')
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    refine Integrable.of_bound hm'.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Function.uncurry, f']
    split_ifs with hp
    · exact le_trans (hC p.1 hp.1 p.2 hp.2) (le_max_left _ _)
    · simp [le_max_right C 0]
  have hlhs : (∫ x in Set.Ioc a b, ∫ y in Set.Ioc c d, f x y) =
      ∫ x in Set.Ioc a b, ∫ y in Set.Ioc c d, f' x y := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    dsimp [f']; rw [if_pos ⟨hx, hy⟩]
  have hrhs : (∫ y in Set.Ioc c d, ∫ x in Set.Ioc a b, f x y) =
      ∫ y in Set.Ioc c d, ∫ x in Set.Ioc a b, f' x y := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    dsimp [f']; rw [if_pos ⟨hx, hy⟩]
  rw [hlhs, hrhs]
  exact MeasureTheory.integral_integral_swap hint'

private lemma interval_swap_gen (a b c d : ℝ)
    (f : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    (hb : ∃ C : ℝ, ∀ x ∈ Set.uIoc a b, ∀ y ∈ Set.uIoc c d, ‖f x y‖ ≤ C) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  obtain ⟨C, hC⟩ := hb
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact interval_swap_of_le hab hcd f hm ⟨C, fun x hx y hy =>
      hC x (by simpa [Set.uIoc_of_le hab] using hx) y (by simpa [Set.uIoc_of_le hcd] using hy)⟩
  · have hinner : ∀ x, (∫ y in c..d, f x y) = -∫ y in d..c, f x y := fun x =>
      intervalIntegral.integral_symm d c
    simp_rw [hinner, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_symm d c]
    congr 1
    exact interval_swap_of_le hab hdc f hm ⟨C, fun x hx y hy =>
      hC x (by simpa [Set.uIoc_of_le hab] using hx) y (by simpa [Set.uIoc_of_ge hdc] using hy)⟩
  · rw [intervalIntegral.integral_symm b a]
    have hswap : ∫ x in b..a, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in b..a, f x y :=
      interval_swap_of_le hba hcd f hm ⟨C, fun x hx y hy =>
        hC x (by simpa [Set.uIoc_of_ge hba] using hx) y (by simpa [Set.uIoc_of_le hcd] using hy)⟩
    rw [hswap]
    have hcon : (∫ y in c..d, ∫ x in b..a, f x y) = ∫ y in c..d, -∫ x in a..b, f x y :=
      intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_symm a b
    rw [hcon, intervalIntegral.integral_neg, neg_neg]
  · have hinner : ∀ x, (∫ y in c..d, f x y) = -∫ y in d..c, f x y := fun x =>
      intervalIntegral.integral_symm d c
    simp_rw [hinner, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm d c, neg_neg]
    have hswap : ∫ x in b..a, ∫ y in d..c, f x y = ∫ y in d..c, ∫ x in b..a, f x y :=
      interval_swap_of_le hba hdc f hm ⟨C, fun x hx y hy =>
        hC x (by simpa [Set.uIoc_of_ge hba] using hx) y (by simpa [Set.uIoc_of_ge hdc] using hy)⟩
    rw [hswap]
    have hcon : (∫ y in d..c, ∫ x in b..a, f x y) = ∫ y in d..c, -∫ x in a..b, f x y :=
      intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_symm a b
    rw [hcon, intervalIntegral.integral_neg]

/-! ### Part 1: Exact evaluation of `triangleMass` -/

private lemma massFormula_pos {n : ℝ} (hn : 1 < n) : 0 < OMA.S_mo_277035.massFormula n := by
  unfold OMA.S_mo_277035.massFormula
  by_cases hn2 : n ≤ 2
  · rw [max_eq_left (by linarith)]
    have hn1 : 0 < n - 1 := by linarith
    linarith [pow_pos hn1 3]
  · rw [max_eq_right (by linarith)]
    have hn1 : 0 < n - 1 := by linarith
    have hlt : n - 2 < n - 1 := by linarith
    have hn2_pos : 0 ≤ n - 2 := by linarith
    have hcube : (n - 2) ^ 3 ≤ (n - 1) ^ 3 := pow_le_pow_left₀ hn2_pos hlt.le 3
    have hpos3 : 0 < (n - 1) ^ 3 := pow_pos hn1 3
    linarith

private lemma fail_c_ge_eq {n a b : ℝ} (ha1 : 1 ≤ a) (han : a ≤ n) (_hb1 : 1 ≤ b) (_hbn : b ≤ n) :
    ∫ c in (1 : ℝ)..n, (if a + b ≤ c then (1 : ℝ) else 0) = max 0 (n - a - b) := by
  have hn1 : 1 ≤ n := le_trans ha1 han
  by_cases hnab : n ≤ a + b
  · rw [max_eq_left (by linarith)]
    rw [intervalIntegral.integral_of_le hn1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc => ?_
    rw [if_neg (by linarith [hc.1, hc.2])]
  · push Not at hnab
    have hab1 : 1 ≤ a + b := by linarith
    rw [max_eq_right (by linarith)]
    have hint : ∀ u v, IntervalIntegrable (fun c => if a + b ≤ c then (1 : ℝ) else 0) volume u v :=
      fun u v => intervalIntegrable_of_measurable_bound 1
        (measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const)
        (fun c _ => by split_ifs <;> norm_num)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 (a + b)) (hint (a + b) n)
    have hleft : ∫ c in (1 : ℝ)..(a + b), (if a + b ≤ c then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hab1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc => ?_
      rw [if_neg (by linarith [hc.2])]
    have hright : ∫ c in (a + b)..n, (if a + b ≤ c then (1 : ℝ) else 0) = n - (a + b) := by
      rw [intervalIntegral.integral_of_le hnab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ c in Set.Ioo (a + b) n, (if a + b ≤ c then (1 : ℝ) else 0) =
          ∫ _c in Set.Ioo (a + b) n, (1 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
        rw [if_pos hc.1.le]
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hnab.le]
      simp
    linarith

private lemma fail_c_le_eq {n a b : ℝ} (ha1 : 1 ≤ a) (han : a ≤ n) (_hb1 : 1 ≤ b) (_hbn : b ≤ n) :
    ∫ c in (1 : ℝ)..n, (if b + c ≤ a then (1 : ℝ) else 0) = max 0 (a - b - 1) := by
  have hn1 : 1 ≤ n := le_trans ha1 han
  by_cases hba1 : a - b ≤ 1
  · rw [max_eq_left (by linarith)]
    rw [intervalIntegral.integral_of_le hn1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc => ?_
    rw [if_neg (by linarith [hc.1])]
  · push Not at hba1
    have habn : a - b ≤ n := by linarith
    rw [max_eq_right (by linarith)]
    have hint : ∀ u v, IntervalIntegrable (fun c => if b + c ≤ a then (1 : ℝ) else 0) volume u v :=
      fun u v => intervalIntegrable_of_measurable_bound 1
        (measurable_const.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
          measurable_const)
        (fun c _ => by split_ifs <;> norm_num)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 (a - b)) (hint (a - b) n)
    have hleft : ∫ c in (1 : ℝ)..(a - b), (if b + c ≤ a then (1 : ℝ) else 0) = a - b - 1 := by
      rw [intervalIntegral.integral_of_le hba1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ c in Set.Ioo 1 (a - b), (if b + c ≤ a then (1 : ℝ) else 0) =
          ∫ _c in Set.Ioo 1 (a - b), (1 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
        rw [if_pos (by linarith [hc.2])]
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hba1.le]
      simp
    have hright : ∫ c in (a - b)..n, (if b + c ≤ a then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le habn, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc => ?_
      rw [if_neg (by linarith [hc.1])]
    linarith

private lemma int_sq_linear_left {u v : ℝ} (_huv : u ≤ v) :
    ∫ x in u..v, (v - x) = (v - u) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => -((v - t) ^ 2) / 2) (v - x) x := by
    intro x _
    have h1 : HasDerivAt (fun t => v - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub v
    have h2 : HasDerivAt (fun t => (v - t) ^ 2) (2 * (v - x) ^ 1 * (-1)) x := h1.pow 2
    have h3 : HasDerivAt (fun t => -((v - t) ^ 2) / 2)
        (-(2 * (v - x) ^ 1 * (-1)) / 2) x := (h2.neg).div_const 2
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u v)]
  ring

private lemma int_sq_linear_right {u v : ℝ} (_huv : u ≤ v) :
    ∫ x in u..v, (x - u) = (v - u) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => (t - u) ^ 2 / 2) (x - u) x := by
    intro x _
    have h1 : HasDerivAt (fun t => t - u) 1 x := (hasDerivAt_id x).sub_const u
    have h2 : HasDerivAt (fun t => (t - u) ^ 2) (2 * (x - u) ^ 1 * 1) x := h1.pow 2
    have h3 : HasDerivAt (fun t => (t - u) ^ 2 / 2) (2 * (x - u) ^ 1 * 1 / 2) x := h2.div_const 2
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u v)]
  ring

private lemma int_cube_linear_left {u v : ℝ} (_huv : u ≤ v) :
    ∫ x in u..v, (v - x) ^ 2 / 2 = (v - u) ^ 3 / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => -((v - t) ^ 3) / 6) ((v - x) ^ 2 / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => v - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub v
    have h2 : HasDerivAt (fun t => (v - t) ^ 3) (3 * (v - x) ^ 2 * (-1)) x := h1.pow 3
    have h3 : HasDerivAt (fun t => -((v - t) ^ 3) / 6)
        (-(3 * (v - x) ^ 2 * (-1)) / 6) x := (h2.neg).div_const 6
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u v)]
  ring

private lemma int_cube_linear_right {u v : ℝ} (_huv : u ≤ v) :
    ∫ x in u..v, (x - u) ^ 2 / 2 = (v - u) ^ 3 / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => (t - u) ^ 3 / 6) ((x - u) ^ 2 / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => t - u) 1 x := (hasDerivAt_id x).sub_const u
    have h2 : HasDerivAt (fun t => (t - u) ^ 3) (3 * (x - u) ^ 2 * 1) x := h1.pow 3
    have h3 : HasDerivAt (fun t => (t - u) ^ 3 / 6) (3 * (x - u) ^ 2 * 1 / 6) x := h2.div_const 6
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u v)]
  ring

private lemma fail_int_sub1_pw {n a : ℝ} (hn2 : 2 < n) (ha1 : 1 ≤ a) (_han : a ≤ n) :
    ∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b) =
      if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0 := by
  have hn1 : 1 ≤ n := by linarith
  have hcont : Continuous (fun b => max (0 : ℝ) (n - a - b)) := by fun_prop
  by_cases ha_le : a ≤ n - 1
  · rw [if_pos ha_le]
    have hna1 : 1 ≤ n - a := by linarith
    have hnan : n - a ≤ n := by linarith
    have hsplit : (∫ b in (1 : ℝ)..(n - a), max (0 : ℝ) (n - a - b)) +
        (∫ b in (n - a)..n, max (0 : ℝ) (n - a - b)) =
        ∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 1 (n - a)) (hcont.intervalIntegrable (n - a) n)
    have hleft : ∫ b in (1 : ℝ)..(n - a), max (0 : ℝ) (n - a - b) = (n - a - 1) ^ 2 / 2 := by
      have hc : ∫ b in (1 : ℝ)..(n - a), max (0 : ℝ) (n - a - b) =
          ∫ b in (1 : ℝ)..(n - a), ((n - a) - b) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le hna1] at hb
        rw [max_eq_right (by linarith [hb.2])]
      rw [hc, int_sq_linear_left hna1]
    have hright : ∫ b in (n - a)..n, max (0 : ℝ) (n - a - b) = 0 := by
      have hc : ∫ b in (n - a)..n, max (0 : ℝ) (n - a - b) = ∫ _b in (n - a)..n, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le hnan] at hb
        exact max_eq_left (by linarith [hb.1])
      rw [hc]; simp
    linarith
  · rw [if_neg ha_le]
    push Not at ha_le
    have hc : ∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le hn1] at hb
      exact max_eq_left (by linarith [hb.1])
    rw [hc]; simp

private lemma fail_int_sub2_pw {n a : ℝ} (_hn2 : 2 < n) (_ha1 : 1 ≤ a) (han : a ≤ n) :
    ∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1) =
      if 2 ≤ a then (a - 2) ^ 2 / 2 else 0 := by
  have hn1 : 1 ≤ n := by linarith
  have hcont : Continuous (fun b => max (0 : ℝ) (a - b - 1)) := by fun_prop
  by_cases ha2 : 2 ≤ a
  · rw [if_pos ha2]
    have ha1_le : 1 ≤ a - 1 := by linarith
    have han_le : a - 1 ≤ n := by linarith
    have hsplit : (∫ b in (1 : ℝ)..(a - 1), max (0 : ℝ) (a - b - 1)) +
        (∫ b in (a - 1)..n, max (0 : ℝ) (a - b - 1)) =
        ∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 1 (a - 1)) (hcont.intervalIntegrable (a - 1) n)
    have hleft : ∫ b in (1 : ℝ)..(a - 1), max (0 : ℝ) (a - b - 1) = (a - 2) ^ 2 / 2 := by
      have hc : ∫ b in (1 : ℝ)..(a - 1), max (0 : ℝ) (a - b - 1) =
          ∫ b in (1 : ℝ)..(a - 1), ((a - 1) - b) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le ha1_le] at hb
        rw [max_eq_right (by linarith [hb.2])]; ring
      rw [hc, int_sq_linear_left ha1_le]; ring
    have hright : ∫ b in (a - 1)..n, max (0 : ℝ) (a - b - 1) = 0 := by
      have hc : ∫ b in (a - 1)..n, max (0 : ℝ) (a - b - 1) = ∫ _b in (a - 1)..n, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le han_le] at hb
        exact max_eq_left (by linarith [hb.1])
      rw [hc]; simp
    linarith
  · rw [if_neg ha2]
    push Not at ha2
    have hc : ∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le hn1] at hb
      exact max_eq_left (by linarith [hb.1])
    rw [hc]; simp

private lemma fail_int_sub3_pw {n a : ℝ} (_hn2 : 2 < n) (ha1 : 1 ≤ a) (_han : a ≤ n) :
    ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) =
      if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0 := by
  have hn1 : 1 ≤ n := by linarith
  have hcont : Continuous (fun b => max (0 : ℝ) (b - a - 1)) := by fun_prop
  by_cases ha_le : a ≤ n - 1
  · rw [if_pos ha_le]
    have h1a : 1 ≤ a + 1 := by linarith
    have ha1n : a + 1 ≤ n := by linarith
    have hsplit : (∫ b in (1 : ℝ)..(a + 1), max (0 : ℝ) (b - a - 1)) +
        (∫ b in (a + 1)..n, max (0 : ℝ) (b - a - 1)) =
        ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 1 (a + 1)) (hcont.intervalIntegrable (a + 1) n)
    have hleft : ∫ b in (1 : ℝ)..(a + 1), max (0 : ℝ) (b - a - 1) = 0 := by
      have hc : ∫ b in (1 : ℝ)..(a + 1), max (0 : ℝ) (b - a - 1) =
          ∫ _b in (1 : ℝ)..(a + 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le h1a] at hb
        exact max_eq_left (by linarith [hb.2])
      rw [hc]; simp
    have hright : ∫ b in (a + 1)..n, max (0 : ℝ) (b - a - 1) = (n - a - 1) ^ 2 / 2 := by
      have hc : ∫ b in (a + 1)..n, max (0 : ℝ) (b - a - 1) =
          ∫ b in (a + 1)..n, (b - (a + 1)) := by
        refine intervalIntegral.integral_congr fun b hb => ?_
        rw [Set.uIcc_of_le ha1n] at hb
        rw [max_eq_right (by linarith [hb.1])]; ring
      rw [hc, int_sq_linear_right ha1n]; ring
    linarith
  · rw [if_neg ha_le]
    push Not at ha_le
    have hc : ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) = ∫ _b in (1 : ℝ)..n, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun b hb => ?_
      rw [Set.uIcc_of_le hn1] at hb
      exact max_eq_left (by linarith [hb.2])
    rw [hc]; simp

private lemma fail_int_sub1 {n : ℝ} (hn2 : 2 < n) :
    ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b) = (n - 2) ^ 3 / 6 := by
  have hn1 : 1 ≤ n := by linarith
  have hmid : ∀ a ∈ Set.uIcc (1 : ℝ) n,
      (∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b)) =
        if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0 := by
    intro a ha
    rw [Set.uIcc_of_le hn1] at ha
    exact fail_int_sub1_pw hn2 ha.1 ha.2
  rw [intervalIntegral.integral_congr hmid]
  have hcont : Continuous (fun a => if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) := by
    refine Continuous.if ?_ (by fun_prop) continuous_const
    intro a ha
    change a ∈ frontier (Set.Iic (n - 1)) at ha
    rw [frontier_Iic, Set.mem_singleton_iff] at ha
    subst ha
    ring
  have hsplit : (∫ a in (1 : ℝ)..(n - 1), if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) +
      (∫ a in (n - 1)..n, if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) =
      ∫ a in (1 : ℝ)..n, if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 1 (n - 1)) (hcont.intervalIntegrable (n - 1) n)
  have hleft : ∫ a in (1 : ℝ)..(n - 1), (if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) =
      (n - 2) ^ 3 / 6 := by
    have hcongr : ∫ a in (1 : ℝ)..(n - 1), (if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) =
        ∫ a in (1 : ℝ)..(n - 1), ((n - 1) - a) ^ 2 / 2 := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le (by linarith : 1 ≤ n - 1)] at ha
      rw [if_pos ha.2]
      ring
    rw [hcongr, int_cube_linear_left (by linarith)]
    ring
  have hright : ∫ a in (n - 1)..n, (if a ≤ n - 1 then (n - a - 1) ^ 2 / 2 else 0) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
    rw [if_neg (by linarith [ha.1])]
  linarith

private lemma fail_int_sub2 {n : ℝ} (hn2 : 2 < n) :
    ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1) = (n - 2) ^ 3 / 6 := by
  have hn1 : 1 ≤ n := by linarith
  have hmid : ∀ a ∈ Set.uIcc (1 : ℝ) n,
      (∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1)) =
        if 2 ≤ a then (a - 2) ^ 2 / 2 else 0 := by
    intro a ha
    rw [Set.uIcc_of_le hn1] at ha
    exact fail_int_sub2_pw hn2 ha.1 ha.2
  rw [intervalIntegral.integral_congr hmid]
  have hcont : Continuous (fun a => if (2 : ℝ) ≤ a then (a - 2) ^ 2 / 2 else 0) := by
    refine Continuous.if ?_ (by fun_prop) continuous_const
    intro a ha
    change a ∈ frontier (Set.Ici (2 : ℝ)) at ha
    rw [frontier_Ici, Set.mem_singleton_iff] at ha
    subst ha
    ring
  have hsplit : (∫ a in (1 : ℝ)..2, if 2 ≤ a then (a - 2) ^ 2 / 2 else 0) +
      (∫ a in (2 : ℝ)..n, if 2 ≤ a then (a - 2) ^ 2 / 2 else 0) =
      ∫ a in (1 : ℝ)..n, if 2 ≤ a then (a - 2) ^ 2 / 2 else 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 1 2) (hcont.intervalIntegrable 2 n)
  have hleft : ∫ a in (1 : ℝ)..2, (if 2 ≤ a then (a - 2) ^ 2 / 2 else 0) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
    rw [if_neg (by linarith [ha.2])]
  have hright : ∫ a in (2 : ℝ)..n, (if 2 ≤ a then (a - 2) ^ 2 / 2 else 0) = (n - 2) ^ 3 / 6 := by
    have hcongr : ∫ a in (2 : ℝ)..n, (if 2 ≤ a then (a - 2) ^ 2 / 2 else 0) =
        ∫ a in (2 : ℝ)..n, (a - 2) ^ 2 / 2 := by
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le hn2.le] at ha
      rw [if_pos ha.1]
    rw [hcongr, int_cube_linear_right hn2.le]
  linarith

private lemma fail_int_sub3 {n : ℝ} (hn2 : 2 < n) :
    ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) = (n - 2) ^ 3 / 6 := by
  have hn1 : 1 ≤ n := by linarith
  have hswap : ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) =
      ∫ b in (1 : ℝ)..n, ∫ a in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1) := by
    refine interval_swap_of_le hn1 hn1 (fun a b => max (0 : ℝ) (b - a - 1)) (by fun_prop) ?_
    refine ⟨n, fun a ha b hb => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) (by linarith [ha.1, hb.2])
  rw [hswap]
  exact fail_int_sub2 hn2

private lemma triangleMass_eq {n : ℝ} (hn : 1 < n) :
    OMA.S_mo_277035.triangleMass n = OMA.S_mo_277035.massFormula n := by
  unfold OMA.S_mo_277035.triangleMass OMA.S_mo_277035.massFormula
  by_cases hn2 : n ≤ 2
  · rw [max_eq_left (by linarith), zero_pow (by decide), zero_div, sub_zero]
    rw [intervalIntegral.integral_of_le hn.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h1 : ∫ a in Set.Ioo (1 : ℝ) n,
        (∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n,
          if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
        ∫ _a in Set.Ioo (1 : ℝ) n, (n - 1) ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
      rw [intervalIntegral.integral_of_le hn.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h2 : ∫ b in Set.Ioo (1 : ℝ) n,
          (∫ c in (1 : ℝ)..n, if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
          ∫ _b in Set.Ioo (1 : ℝ) n, (n - 1) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
        rw [intervalIntegral.integral_of_le hn.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have h3 : ∫ c in Set.Ioo (1 : ℝ) n,
            (if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
            ∫ _c in Set.Ioo (1 : ℝ) n, (1 : ℝ) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
          rw [if_pos ⟨by linarith [ha.1, hb.1, hc.2], by linarith [hb.1, hc.1, ha.2],
            by linarith [hc.1, ha.1, hb.2]⟩]
        rw [h3, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn.le]
        simp
      rw [h2, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn.le]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hn.le]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · push Not at hn2
    rw [max_eq_right (by linarith)]
    have hite1_int : ∀ a b : ℝ,
        IntervalIntegrable (fun c => if a + b ≤ c then (1 : ℝ) else 0) volume 1 n := fun a b =>
      intervalIntegrable_of_measurable_bound 1
        (measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const)
        (fun c _ => by split_ifs <;> norm_num)
    have hite2_int : ∀ a b : ℝ,
        IntervalIntegrable (fun c => if b + c ≤ a then (1 : ℝ) else 0) volume 1 n := fun a b =>
      intervalIntegrable_of_measurable_bound 1
        (measurable_const.ite (measurableSet_le (measurable_const.add measurable_id) measurable_const)
          measurable_const)
        (fun c _ => by split_ifs <;> norm_num)
    have hite3_int : ∀ a b : ℝ,
        IntervalIntegrable (fun c => if c + a ≤ b then (1 : ℝ) else 0) volume 1 n := fun a b =>
      intervalIntegrable_of_measurable_bound 1
        (measurable_const.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
          measurable_const)
        (fun c _ => by split_ifs <;> norm_num)
    have hcongr_inner : ∀ a ∈ Set.uIcc (1 : ℝ) n, ∀ b ∈ Set.uIcc (1 : ℝ) n,
        (∫ c in (1 : ℝ)..n, if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
          (n - 1) - max (0 : ℝ) (n - a - b) - max (0 : ℝ) (a - b - 1) - max (0 : ℝ) (b - a - 1) := by
      intro a ha b hb
      rw [Set.uIcc_of_le hn.le] at ha hb
      have hfn : ∫ c in (1 : ℝ)..n, (if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
          ∫ c in (1 : ℝ)..n, ((1 : ℝ) - (if a + b ≤ c then 1 else 0) -
            (if b + c ≤ a then 1 else 0) - (if c + a ≤ b then 1 else 0)) := by
        refine intervalIntegral.integral_congr fun c hc => ?_
        rw [Set.uIcc_of_le hn.le] at hc
        by_cases h1 : a + b ≤ c <;> by_cases h2 : b + c ≤ a <;> by_cases h3 : c + a ≤ b <;>
          simp only [h1, h2, h3, ↓reduceIte]
        · exfalso; linarith [ha.1, hb.1, hc.1]
        · exfalso; linarith [ha.1, hb.1, hc.1]
        · exfalso; linarith [ha.1, hb.1, hc.1]
        · rw [if_neg (fun h => by linarith [h.1])]; ring
        · exfalso; linarith [ha.1, hb.1, hc.1]
        · rw [if_neg (fun h => by linarith [h.2.1])]; ring
        · rw [if_neg (fun h => by linarith [h.2.2])]; ring
        · rw [if_pos ⟨by linarith, by linarith, by linarith⟩]; ring
      rw [hfn]
      have h12 : IntervalIntegrable (fun c => (1 : ℝ) - if a + b ≤ c then 1 else 0) volume 1 n :=
        intervalIntegrable_const.sub (hite1_int a b)
      have h123 : IntervalIntegrable
          (fun c => (1 : ℝ) - (if a + b ≤ c then 1 else 0) - if b + c ≤ a then 1 else 0) volume 1 n :=
        h12.sub (hite2_int a b)
      rw [intervalIntegral.integral_sub h123 (hite3_int a b),
        intervalIntegral.integral_sub h12 (hite2_int a b),
        intervalIntegral.integral_sub intervalIntegrable_const (hite1_int a b)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [fail_c_ge_eq ha.1 ha.2 hb.1 hb.2, fail_c_le_eq ha.1 ha.2 hb.1 hb.2]
      have hcomm : (fun c => if c + a ≤ b then (1 : ℝ) else 0) =
          (fun c => if a + c ≤ b then (1 : ℝ) else 0) := by
        ext c; simp [add_comm c a]
      rw [hcomm, fail_c_le_eq hb.1 hb.2 ha.1 ha.2]
    have hcongr_mid : ∀ a ∈ Set.uIcc (1 : ℝ) n,
        (∫ b in (1 : ℝ)..n, ∫ c in (1 : ℝ)..n,
          if a + b > c ∧ b + c > a ∧ c + a > b then (1 : ℝ) else 0) =
          (n - 1) ^ 2 - (∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b)) -
            (∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1)) -
            (∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1)) := by
      intro a ha
      rw [intervalIntegral.integral_congr (hcongr_inner a ha)]
      have hi1 : IntervalIntegrable (fun b => max (0 : ℝ) (n - a - b)) volume 1 n :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun b => max (0 : ℝ) (a - b - 1)) volume 1 n :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun b => max (0 : ℝ) (b - a - 1)) volume 1 n :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hconst_n1 : IntervalIntegrable (fun _ : ℝ => n - 1) volume 1 n :=
        intervalIntegrable_const
      have h12 := hconst_n1.sub hi1
      have h123 := h12.sub hi2
      rw [intervalIntegral.integral_sub h123 hi3, intervalIntegral.integral_sub h12 hi2,
        intervalIntegral.integral_sub hconst_n1 hi1]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr hcongr_mid]
    have ha1 : IntervalIntegrable (fun a => ∫ b in (1 : ℝ)..n, max (0 : ℝ) (n - a - b)) volume 1 n :=
      (continuous_intervalIntegral (by fun_prop)).intervalIntegrable 1 n
    have ha2 : IntervalIntegrable (fun a => ∫ b in (1 : ℝ)..n, max (0 : ℝ) (a - b - 1)) volume 1 n :=
      (continuous_intervalIntegral (by fun_prop)).intervalIntegrable 1 n
    have ha3 : IntervalIntegrable (fun a => ∫ b in (1 : ℝ)..n, max (0 : ℝ) (b - a - 1)) volume 1 n :=
      (continuous_intervalIntegral (by fun_prop)).intervalIntegrable 1 n
    have hconst_sq : IntervalIntegrable (fun _ : ℝ => (n - 1) ^ 2) volume 1 n :=
      intervalIntegrable_const
    have ha12 := hconst_sq.sub ha1
    have ha123 := ha12.sub ha2
    rw [intervalIntegral.integral_sub ha123 ha3, intervalIntegral.integral_sub ha12 ha2,
      intervalIntegral.integral_sub hconst_sq ha1]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [fail_int_sub1 hn2, fail_int_sub2 hn2, fail_int_sub3 hn2]
    ring

/-! ### Part 2: Exact evaluation of `face n z` -/

private lemma integral_sqrt_sub_sq {z k : ℝ} (hz : 0 < z) (hk0 : 0 ≤ k) (hkz : k ≤ z) :
    ∫ d in (-k)..k, √(z ^ 2 - d ^ 2) = OMA.S_mo_277035.chordPrimitive z k := by
  unfold OMA.S_mo_277035.chordPrimitive
  rcases eq_or_lt_of_le hk0 with rfl | hk_pos
  · simp [Real.arcsin_zero]
  · have hlt : -k < k := by linarith
    let F : ℝ → ℝ := fun d => (d * √(z ^ 2 - d ^ 2) + z ^ 2 * Real.arcsin (d / z)) / 2
    have hcont : Continuous F := by unfold F; fun_prop
    have hderiv : ∀ d ∈ Set.Ioo (-k) k, HasDerivAt F (√(z ^ 2 - d ^ 2)) d := by
      intro d hd
      have hdz_lt : d ^ 2 < z ^ 2 := by
        have h1 : -z < d := by linarith [hd.1]
        have h2 : d < z := by linarith [hd.2]
        nlinarith
      have hz2d2_pos : 0 < z ^ 2 - d ^ 2 := by linarith
      have hz2d2_ne : z ^ 2 - d ^ 2 ≠ 0 := hz2d2_pos.ne'
      have hsqrt_pos : 0 < √(z ^ 2 - d ^ 2) := Real.sqrt_pos.mpr hz2d2_pos
      have hsqrt_ne : √(z ^ 2 - d ^ 2) ≠ 0 := hsqrt_pos.ne'
      have hne_m1 : d / z ≠ -1 := by
        intro h
        have : d = -z := by field_simp at h; linarith
        linarith [hd.1]
      have hne_1 : d / z ≠ 1 := by
        intro h
        have : d = z := by field_simp at h; linarith
        linarith [hd.2]
      have hsqrt_ratio : √(1 - (d / z) ^ 2) = √(z ^ 2 - d ^ 2) / z := by
        have hmul : z * √(1 - (d / z) ^ 2) = √(z ^ 2 - d ^ 2) := by
          conv_lhs => arg 1; rw [← Real.sqrt_sq hz.le]
          rw [← Real.sqrt_mul (sq_nonneg z)]
          congr 1
          field_simp [hz.ne']
        exact eq_div_of_mul_eq hz.ne' (by rw [mul_comm]; exact hmul)
      have hsq_sub : HasDerivAt (fun x => z ^ 2 - x ^ 2) (-2 * d) d := by
        have h := (hasDerivAt_pow 2 d).const_sub (z ^ 2)
        exact h.congr_deriv (by simp)
      have hrt : HasDerivAt (fun x => √(z ^ 2 - x ^ 2)) ((-2 * d) / (2 * √(z ^ 2 - d ^ 2))) d :=
        hsq_sub.sqrt hz2d2_ne
      have hprod : HasDerivAt (fun x => x * √(z ^ 2 - x ^ 2))
          (1 * √(z ^ 2 - d ^ 2) + d * ((-2 * d) / (2 * √(z ^ 2 - d ^ 2)))) d :=
        (hasDerivAt_id d).mul hrt
      have harc : HasDerivAt (fun x => Real.arcsin (x / z))
          ((1 / √(1 - (d / z) ^ 2)) * (1 / z)) d := by
        have hc := (Real.hasDerivAt_arcsin hne_m1 hne_1).comp d ((hasDerivAt_id d).div_const z)
        simpa [Function.comp_def] using hc
      have harc_mul : HasDerivAt (fun x => z ^ 2 * Real.arcsin (x / z))
          (z ^ 2 * ((1 / √(1 - (d / z) ^ 2)) * (1 / z))) d := harc.const_mul (z ^ 2)
      have htot := (hprod.fun_add harc_mul).div_const 2
      refine htot.congr_deriv ?_
      rw [hsqrt_ratio]
      field_simp [hz.ne', hsqrt_ne]
      rw [Real.sq_sqrt hz2d2_pos.le]
      ring
    have hint : IntervalIntegrable (fun d => √(z ^ 2 - d ^ 2)) volume (-k) k :=
      Continuous.intervalIntegrable (by fun_prop) (-k) k
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint
      hcont.continuousWithinAt hcont.continuousWithinAt
    rw [hftc]
    simp only [F, neg_div, Real.arcsin_neg, neg_sq]
    ring

private lemma heron_midpoint_sq (s d z : ℝ) :
    OMA.S_mo_277035.heron ((d + s) / 2) ((s - d) / 2) z =
      √((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 := by
  unfold OMA.S_mo_277035.heron
  congr 2
  ring

private noncomputable def faceIntegrand (n z a s : ℝ) : ℝ :=
  if 1 + a ≤ s ∧ s ≤ n + a then OMA.S_mo_277035.heron a (s - a) z else 0

private lemma faceIntegrand_measurable (n z : ℝ) :
    Measurable (Function.uncurry (faceIntegrand n z)) := by
  have hm1 : MeasurableSet {p : ℝ × ℝ | 1 + p.1 ≤ p.2} :=
    measurableSet_le (measurable_const.add measurable_fst) measurable_snd
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ n + p.1} :=
    measurableSet_le measurable_snd (measurable_const.add measurable_fst)
  have hher : Measurable (fun p : ℝ × ℝ => OMA.S_mo_277035.heron p.1 (p.2 - p.1) z) :=
    heron_continuous.measurable.comp
      (measurable_fst.prodMk ((measurable_snd.sub measurable_fst).prodMk measurable_const))
  exact hher.ite (hm1.inter hm2) measurable_const

private lemma chord_integral_restrict {z M : ℝ} (hz : 0 < z) (_hM : 0 ≤ M) :
    ∫ d in (-M)..M, √(z ^ 2 - d ^ 2) = ∫ d in (-min z M)..(min z M), √(z ^ 2 - d ^ 2) := by
  let k : ℝ := min z M
  have hcont : Continuous (fun d => √(z ^ 2 - d ^ 2)) := by fun_prop
  have hsp1 : (∫ d in (-M)..(-k), √(z ^ 2 - d ^ 2)) + ∫ d in (-k)..k, √(z ^ 2 - d ^ 2) =
      ∫ d in (-M)..k, √(z ^ 2 - d ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-M) (-k)) (hcont.intervalIntegrable (-k) k)
  have hsp2 : (∫ d in (-M)..k, √(z ^ 2 - d ^ 2)) + ∫ d in k..M, √(z ^ 2 - d ^ 2) =
      ∫ d in (-M)..M, √(z ^ 2 - d ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-M) k) (hcont.intervalIntegrable k M)
  have hleft : ∫ d in (-M)..(-k), √(z ^ 2 - d ^ 2) = 0 := by
    rcases le_or_gt M z with hMz | hzM
    · have hkM : k = M := min_eq_right hMz
      rw [hkM, intervalIntegral.integral_same]
    · have hkz : k = z := min_eq_left hzM.le
      rw [hkz]
      have hcongr : ∫ d in (-M)..(-z), √(z ^ 2 - d ^ 2) = ∫ _d in (-M)..(-z), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun d hd => ?_
        rw [Set.uIcc_of_le (by linarith only [hzM])] at hd
        exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hd.2, hz])
      rw [hcongr]; simp
  have hright : ∫ d in k..M, √(z ^ 2 - d ^ 2) = 0 := by
    rcases le_or_gt M z with hMz | hzM
    · have hkM : k = M := min_eq_right hMz
      rw [hkM, intervalIntegral.integral_same]
    · have hkz : k = z := min_eq_left hzM.le
      rw [hkz]
      have hcongr : ∫ d in z..M, √(z ^ 2 - d ^ 2) = ∫ _d in z..M, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun d hd => ?_
        rw [Set.uIcc_of_le hzM.le] at hd
        exact Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hd.1, hz])
      rw [hcongr]; simp
  linarith only [hsp1, hsp2, hleft, hright]

private lemma face_inner_s_eq {n z s : ℝ} (hn : 1 < n) (hz1 : 1 ≤ z) (hzn : z ≤ n)
    (hs : s ∈ Set.Ioo 2 (2 * n)) :
    (∫ a in (1 : ℝ)..n, faceIntegrand n z a s) =
      if s ≤ max z 2 then 0 else
        √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 := by
  let lo : ℝ := max 1 (s - n)
  let hi : ℝ := min n (s - 1)
  have hlo1 : 1 ≤ lo := le_max_left _ _
  have hhi_n : hi ≤ n := min_le_left _ _
  have hlo_hi : lo ≤ hi :=
    max_le (le_min hn.le (by linarith only [hs.1])) (le_min (by linarith only [hs.2]) (by linarith only [hn]))
  have hg_meas := faceIntegrand_measurable n z
  have hg_int : ∀ u v : ℝ, IntervalIntegrable (fun a => faceIntegrand n z a s) volume u v := fun u v =>
    intervalIntegrable_of_measurable_bound (3 * (2 * n) ^ 2)
      (hg_meas.comp (measurable_id.prodMk measurable_const))
      fun a _ => by
        unfold faceIntegrand
        split_ifs with h
        · rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
          have ha_abs : |a| ≤ 2 * n := by
            rw [abs_le]; constructor <;> linarith only [h.1, h.2, hs.1, hs.2, hn]
          have hsa_abs : |s - a| ≤ 2 * n := by
            rw [abs_le]; constructor <;> linarith only [h.1, h.2, hs.1, hs.2, hn]
          have hz_abs : |z| ≤ 2 * n := by
            rw [abs_le]; constructor <;> linarith only [hz1, hzn, hn]
          exact heron_abs_bound (by linarith only [hn]) ha_abs hsa_abs hz_abs
        · rw [norm_zero]; positivity
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 1 lo) (hg_int lo hi)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hg_int 1 hi) (hg_int hi n)
  have hleft : ∫ a in (1 : ℝ)..lo, faceIntegrand n z a s = 0 := by
    rw [intervalIntegral.integral_of_le hlo1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
    have hal : a < s - n := by
      by_contra hge
      push Not at hge
      have : lo ≤ a := max_le ha.1.le hge
      linarith only [ha.2, this]
    unfold faceIntegrand
    rw [if_neg (fun h => by linarith only [h.2, hal])]
  have hright : ∫ a in hi..n, faceIntegrand n z a s = 0 := by
    rw [intervalIntegral.integral_of_le hhi_n, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
    have hha : s - 1 < a := by
      by_contra hle
      push Not at hle
      have : a ≤ hi := le_min ha.2.le hle
      linarith only [ha.1, this]
    unfold faceIntegrand
    rw [if_neg (fun h => by linarith only [h.1, hha])]
  have hmid : ∫ a in lo..hi, faceIntegrand n z a s =
      ∫ a in lo..hi, OMA.S_mo_277035.heron a (s - a) z := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le hlo_hi] at ha
    have hlo' : s - n ≤ a := (le_max_right _ _).trans ha.1
    have hhi' : a ≤ s - 1 := ha.2.trans (min_le_right _ _)
    unfold faceIntegrand
    rw [if_pos ⟨by linarith only [hhi'], by linarith only [hlo']⟩]
  have ha_eq : ∫ a in (1 : ℝ)..n, faceIntegrand n z a s = ∫ a in lo..hi, OMA.S_mo_277035.heron a (s - a) z := by
    linarith only [hsp1, hsp2, hleft, hright, hmid]
  rw [ha_eq]
  let M : ℝ := min (s - 2) (2 * n - s)
  have hM0 : 0 ≤ M := le_min (by linarith only [hs.1]) (by linarith only [hs.2])
  have hlo_sub : 2 * (lo + -(s / 2)) = -M := by
    dsimp [lo, M]
    rcases le_total 1 (s - n) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith only [h])]; ring
    · rw [max_eq_left h, min_eq_left (by linarith only [h])]; ring
  have hhi_sub : 2 * (hi + -(s / 2)) = M := by
    dsimp [hi, M]
    rcases le_total n (s - 1) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith only [h])]; ring
    · rw [min_eq_right h, min_eq_left (by linarith only [h])]; ring
  have hsubst : ∫ a in lo..hi, OMA.S_mo_277035.heron a (s - a) z =
      (2 : ℝ)⁻¹ * ∫ d in (-M)..M, OMA.S_mo_277035.heron ((d + s) / 2) ((s - d) / 2) z := by
    have h1 : ∫ a in lo..hi, OMA.S_mo_277035.heron a (s - a) z =
        ∫ x in (lo + -(s / 2))..(hi + -(s / 2)),
          OMA.S_mo_277035.heron ((2 * x + s) / 2) ((s - 2 * x) / 2) z := by
      have hc := intervalIntegral.integral_comp_add_right
        (a := lo) (b := hi)
        (fun x => OMA.S_mo_277035.heron ((2 * x + s) / 2) ((s - 2 * x) / 2) z) (-(s / 2))
      refine Eq.trans ?_ hc
      refine intervalIntegral.integral_congr fun a _ => ?_
      rw [show (2 * (a + -(s / 2)) + s) / 2 = a by ring,
        show (s - 2 * (a + -(s / 2))) / 2 = s - a by ring]
    have h2 := intervalIntegral.integral_comp_mul_left
      (a := lo + -(s / 2)) (b := hi + -(s / 2))
      (fun d => OMA.S_mo_277035.heron ((d + s) / 2) ((s - d) / 2) z)
      (hc := (by norm_num : (2 : ℝ) ≠ 0))
    rw [h1, h2, smul_eq_mul, hlo_sub, hhi_sub]
  rw [hsubst]
  have hcongr_d : ∫ d in (-M)..M, OMA.S_mo_277035.heron ((d + s) / 2) ((s - d) / 2) z =
      ∫ d in (-M)..M, √((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 :=
    intervalIntegral.integral_congr fun d _ => heron_midpoint_sq s d z
  rw [hcongr_d]
  by_cases hsz : s ≤ max z 2
  · rw [if_pos hsz]
    have hsz' : s ≤ z := by
      rcases le_total z 2 with hz2 | hz2
      · exfalso; rw [max_eq_right hz2] at hsz; linarith only [hs.1, hsz]
      · rw [max_eq_left hz2] at hsz; exact hsz
    have hzero : ∫ d in (-M)..M, √((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 =
        ∫ _d in (-M)..M, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun d hd => ?_
      rw [Set.uIcc_of_le (by linarith only [hM0])] at hd
      have hdM : |d| ≤ M := abs_le.mpr ⟨hd.1, hd.2⟩
      have hMs : M ≤ s := le_trans (min_le_left _ _) (by linarith only)
      have hdz_abs : |d| ≤ z := hdM.trans (hMs.trans hsz')
      have hd_z : d ^ 2 ≤ z ^ 2 := by
        have hab := abs_le.mp hdz_abs
        nlinarith only [hab.1, hab.2, hz1]
      have hs_z : s ^ 2 ≤ z ^ 2 := by nlinarith only [hs.1, hsz']
      have hnp : (s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs_z]) (by linarith only [hd_z])
      rw [Real.sqrt_eq_zero_of_nonpos hnp, zero_div]
    rw [hzero]; simp
  · rw [if_neg hsz]
    push Not at hsz
    have hzs : z ≤ s := (le_max_left z 2).trans hsz.le
    have hs2_nn : 0 ≤ s ^ 2 - z ^ 2 := by nlinarith only [hz1, hzs]
    have hmul_rt : ∫ d in (-M)..M, √((s ^ 2 - z ^ 2) * (z ^ 2 - d ^ 2)) / 4 =
        (√(s ^ 2 - z ^ 2) / 4) * ∫ d in (-M)..M, √(z ^ 2 - d ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun d _ => ?_
      rw [Real.sqrt_mul hs2_nn]
      ring
    rw [hmul_rt]
    let k : ℝ := OMA.S_mo_277035.spanAt n z s
    have hk0 : 0 ≤ k := le_min (by linarith only [hz1]) hM0
    have hkz : k ≤ z := min_le_left _ _
    have hd_restrict : ∫ d in (-M)..M, √(z ^ 2 - d ^ 2) = ∫ d in (-k)..k, √(z ^ 2 - d ^ 2) :=
      chord_integral_restrict (by linarith only [hz1]) hM0
    rw [hd_restrict, integral_sqrt_sub_sq (by linarith only [hz1]) hk0 hkz]
    ring

private lemma face_eq {n z : ℝ} (hn : 1 < n) (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    OMA.S_mo_277035.face n z =
      ∫ a in (1 : ℝ)..n, ∫ b in (1 : ℝ)..n, OMA.S_mo_277035.heron a b z := by
  let g : ℝ → ℝ → ℝ := faceIntegrand n z
  have hg_meas : Measurable (Function.uncurry g) := faceIntegrand_measurable n z
  have hinner_b : ∀ a ∈ Set.uIcc (1 : ℝ) n,
      (∫ b in (1 : ℝ)..n, OMA.S_mo_277035.heron a b z) = ∫ s in (2 : ℝ)..(2 * n), g a s := by
    intro a ha
    rw [Set.uIcc_of_le hn.le] at ha
    have hshift : ∫ b in (1 : ℝ)..n, OMA.S_mo_277035.heron a b z =
        ∫ s in (1 + a)..(n + a), OMA.S_mo_277035.heron a (s - a) z := by
      have h := intervalIntegral.integral_comp_add_right
        (fun s => OMA.S_mo_277035.heron a (s - a) z) a (a := 1) (b := n)
      simp only [add_sub_cancel_right] at h
      exact h
    rw [hshift]
    have hg_int : ∀ u v : ℝ, IntervalIntegrable (g a) volume u v := fun u v =>
      intervalIntegrable_of_measurable_bound (3 * n ^ 2)
        (hg_meas.comp (measurable_const.prodMk measurable_id))
        fun s _ => by
          unfold g faceIntegrand
          split_ifs with h
          · rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
            exact heron_le_bound (by linarith only [hn]) (by linarith only [ha.1]) ha.2
              (by linarith only [h.1]) (by linarith only [h.2]) (by linarith only [hz1]) hzn
          · rw [norm_zero]; positivity
    have h1a : (2 : ℝ) ≤ 1 + a := by linarith only [ha.1]
    have hna : 1 + a ≤ n + a := by linarith only [hn]
    have h2n : n + a ≤ 2 * n := by linarith only [ha.2]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hg_int 2 (1 + a)) (hg_int (1 + a) (n + a))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hg_int 2 (n + a)) (hg_int (n + a) (2 * n))
    have hleft : ∫ s in (2 : ℝ)..(1 + a), g a s = 0 := by
      rw [intervalIntegral.integral_of_le h1a, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      unfold g faceIntegrand
      rw [if_neg (fun h => by linarith only [hs.2, h.1])]
    have hright : ∫ s in (n + a)..(2 * n), g a s = 0 := by
      rw [intervalIntegral.integral_of_le h2n, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      unfold g faceIntegrand
      rw [if_neg (fun h => by linarith only [hs.1, h.2])]
    have hmid : ∫ s in (1 + a)..(n + a), g a s =
        ∫ s in (1 + a)..(n + a), OMA.S_mo_277035.heron a (s - a) z := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hna] at hs
      unfold g faceIntegrand
      rw [if_pos ⟨hs.1, hs.2⟩]
    linarith only [hsp1, hsp2, hleft, hright, hmid]
  have houter_b : ∫ a in (1 : ℝ)..n, (∫ b in (1 : ℝ)..n, OMA.S_mo_277035.heron a b z) =
      ∫ a in (1 : ℝ)..n, ∫ s in (2 : ℝ)..(2 * n), g a s :=
    intervalIntegral.integral_congr hinner_b
  rw [houter_b]
  have hswap : ∫ a in (1 : ℝ)..n, ∫ s in (2 : ℝ)..(2 * n), g a s =
      ∫ s in (2 : ℝ)..(2 * n), ∫ a in (1 : ℝ)..n, g a s := by
    refine interval_swap_of_le hn.le (by linarith only [hn]) g hg_meas ⟨3 * n ^ 2, fun a ha s _ => ?_⟩
    unfold g faceIntegrand
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
      exact heron_le_bound (by linarith only [hn]) (by linarith only [ha.1]) ha.2
        (by linarith only [h.1]) (by linarith only [h.2]) (by linarith only [hz1]) hzn
    · rw [norm_zero]; positivity
  rw [hswap]
  have hinner_s : ∀ s ∈ Set.Ioo (2 : ℝ) (2 * n),
      (∫ a in (1 : ℝ)..n, g a s) =
        if s ≤ max z 2 then 0 else
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 :=
    fun s hs => face_inner_s_eq hn hz1 hzn hs
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner_s]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  unfold OMA.S_mo_277035.face
  rw [← intervalIntegral.integral_div]
  by_cases hz2 : z ≤ 2
  · have hmax2 : max z 2 = 2 := max_eq_right hz2
    rw [hmax2]
    symm
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo (2 : ℝ) (2 * n),
        (if s ≤ 2 then 0 else
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) =
        ∫ s in Set.Ioo (2 : ℝ) (2 * n),
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      rw [if_neg (by linarith [hs.1])]
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  · push Not at hz2
    have hmaxz : max z 2 = z := max_eq_left hz2.le
    rw [hmaxz]
    have hcont : Continuous (fun s => if s ≤ z then (0 : ℝ) else
        √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) := by
      refine Continuous.if ?_ continuous_const ?_
      · intro s hs
        change s ∈ frontier (Set.Iic z) at hs
        rw [frontier_Iic, Set.mem_singleton_iff] at hs
        subst hs
        simp
      · unfold OMA.S_mo_277035.chordPrimitive OMA.S_mo_277035.spanAt
        fun_prop
    have hsp :
        (∫ s in (2 : ℝ)..z,
          if s ≤ z then (0 : ℝ) else
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) +
        (∫ s in z..(2 * n),
          if s ≤ z then (0 : ℝ) else
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) =
        ∫ s in (2 : ℝ)..(2 * n),
          if s ≤ z then (0 : ℝ) else
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 2 z) (hcont.intervalIntegrable z (2 * n))
    have hleft : ∫ s in (2 : ℝ)..z,
        (if s ≤ z then (0 : ℝ) else
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) = 0 := by
      have hcongr : ∫ s in (2 : ℝ)..z,
          (if s ≤ z then (0 : ℝ) else
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) =
          ∫ _s in (2 : ℝ)..z, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hz2.le] at hs
        rw [if_pos hs.2]
      rw [hcongr]; simp
    have hright : ∫ s in z..(2 * n),
        (if s ≤ z then (0 : ℝ) else
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) =
        ∫ s in z..(2 * n),
          √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hc : ∫ s in Set.Ioo z (2 * n),
          (if s ≤ z then (0 : ℝ) else
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8) =
          ∫ s in Set.Ioo z (2 * n),
            √(s ^ 2 - z ^ 2) * OMA.S_mo_277035.chordPrimitive z (OMA.S_mo_277035.spanAt n z s) / 8 := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        rw [if_neg (by linarith [hs.1])]
      rw [hc, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith only [hz2, hzn])]
    linarith only [hsp, hleft, hright]

/-! ### Part 3: Radial scaling derivative at `t = 1` -/

private def boxJ (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) : ℝ :=
  ∫ u in x₁..y₁, ∫ v in x₂..y₂, ∫ w in x₃..y₃, OMA.S_mo_277035.heron u v w

private def cubeH (x y : ℝ) : ℝ := boxJ x y x y x y

private def slicePhi (x y z : ℝ) : ℝ :=
  ∫ u in x..y, ∫ v in x..y, OMA.S_mo_277035.heron u v z

private def slicePsi (x₁ y₁ x₂ y₂ z : ℝ) : ℝ :=
  ∫ u in x₁..y₁, ∫ w in x₂..y₂, OMA.S_mo_277035.heron u z w

private lemma slicePhi_continuous (x y : ℝ) : Continuous (slicePhi x y) := by
  have h1 : Continuous (Function.uncurry fun z u => ∫ v in x..y, OMA.S_mo_277035.heron u v z) := by
    let F : ℝ × ℝ → ℝ → ℝ := fun p v => OMA.S_mo_277035.heron p.2 v p.1
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := |y - x| + 1
    have hL : 0 < L := by positivity
    let K : Set ((ℝ × ℝ) × ℝ) :=
      (Set.Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Set.Icc (p₀.2 - 1) (p₀.2 + 1)) ×ˢ Set.uIcc x y
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
    have huc : UniformContinuousOn (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2) K :=
      hK.uniformContinuousOn_of_continuous
        ((heron_continuous.comp (continuous_fst.snd.prodMk (continuous_snd.prodMk continuous_fst.fst))).continuousOn)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / L) (div_pos hε hL)
    refine ⟨min δ 1, lt_min hδ_pos one_pos, fun p hp => ?_⟩
    have hp_d1 : dist p.1 p₀.1 < 1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_right _ _))
    have hp_d2 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
    have hp_dd : dist p p₀ < δ := lt_of_lt_of_le hp (min_le_left _ _)
    have hp1_mem : p.1 ∈ Set.Icc (p₀.1 - 1) (p₀.1 + 1) := by
      rw [Real.dist_eq, abs_lt] at hp_d1
      exact ⟨by linarith, by linarith⟩
    have hp2_mem : p.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := by
      rw [Real.dist_eq, abs_lt] at hp_d2
      exact ⟨by linarith, by linarith⟩
    have hp₀1_mem : p₀.1 ∈ Set.Icc (p₀.1 - 1) (p₀.1 + 1) := ⟨by linarith, by linarith⟩
    have hp₀2_mem : p₀.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := ⟨by linarith, by linarith⟩
    have hi1 : IntervalIntegrable (F p) volume x y :=
      Continuous.intervalIntegrable (heron_continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) x y
    have hi2 : IntervalIntegrable (F p₀) volume x y :=
      Continuous.intervalIntegrable (heron_continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) x y
    change ‖(∫ v in x..y, F p v) - (∫ v in x..y, F p₀ v)‖ < ε
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hbound : ‖∫ v in x..y, (F p v - F p₀ v)‖ ≤ (ε / L) * |y - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      have hv' := Set.uIoc_subset_uIcc hv
      have hdist : dist (p, v) (p₀, v) < δ := by
        simpa [Prod.dist_eq, hp_dd] using hp_dd
      exact (hδ (p, v) ⟨⟨hp1_mem, hp2_mem⟩, hv'⟩ (p₀, v) ⟨⟨hp₀1_mem, hp₀2_mem⟩, hv'⟩ hdist).le
    have hlt : (ε / L) * |y - x| < ε := by
      have h1 : |y - x| < L := by dsimp [L]; linarith
      calc
        (ε / L) * |y - x| < (ε / L) * L := mul_lt_mul_of_pos_left h1 (div_pos hε hL)
        _ = ε := div_mul_cancel₀ ε hL.ne'
    exact lt_of_le_of_lt hbound hlt
  exact continuous_intervalIntegral h1

private lemma continuous_inner_w (x y : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ w in x..y, OMA.S_mo_277035.heron p.1 p.2 w) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := |y - x| + 1
  have hL : 0 < L := by positivity
  let K : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Set.Icc (p₀.2 - 1) (p₀.2 + 1)) ×ˢ Set.uIcc x y
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_uIcc
  have huc : UniformContinuousOn
      (fun q : (ℝ × ℝ) × ℝ => OMA.S_mo_277035.heron q.1.1 q.1.2 q.2) K :=
    hK.uniformContinuousOn_of_continuous
      ((heron_continuous.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).continuousOn)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / L) (div_pos hε hL)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun p hp => ?_⟩
  have hp_d1 : dist p.1 p₀.1 < 1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have hp_d2 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp (min_le_right _ _))
  have hp_dd : dist p p₀ < δ := lt_of_lt_of_le hp (min_le_left _ _)
  have hp1_mem : p.1 ∈ Set.Icc (p₀.1 - 1) (p₀.1 + 1) := by
    rw [Real.dist_eq, abs_lt] at hp_d1; exact ⟨by linarith, by linarith⟩
  have hp2_mem : p.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := by
    rw [Real.dist_eq, abs_lt] at hp_d2; exact ⟨by linarith, by linarith⟩
  have hp₀1_mem : p₀.1 ∈ Set.Icc (p₀.1 - 1) (p₀.1 + 1) := ⟨by linarith, by linarith⟩
  have hp₀2_mem : p₀.2 ∈ Set.Icc (p₀.2 - 1) (p₀.2 + 1) := ⟨by linarith, by linarith⟩
  have hi1 : IntervalIntegrable (fun w => OMA.S_mo_277035.heron p.1 p.2 w) volume x y :=
    Continuous.intervalIntegrable (heron_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) x y
  have hi2 : IntervalIntegrable (fun w => OMA.S_mo_277035.heron p₀.1 p₀.2 w) volume x y :=
    Continuous.intervalIntegrable (heron_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) x y
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi2]
  have hbound : ‖∫ w in x..y, (OMA.S_mo_277035.heron p.1 p.2 w - OMA.S_mo_277035.heron p₀.1 p₀.2 w)‖ ≤
      (ε / L) * |y - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
    have hw' := Set.uIoc_subset_uIcc hw
    have hdist : dist (p, w) (p₀, w) < δ := by simpa [Prod.dist_eq, hp_dd] using hp_dd
    exact (hδ (p, w) ⟨⟨hp1_mem, hp2_mem⟩, hw'⟩ (p₀, w) ⟨⟨hp₀1_mem, hp₀2_mem⟩, hw'⟩ hdist).le
  have hlt : (ε / L) * |y - x| < ε := by
    have h1 : |y - x| < L := by dsimp [L]; linarith
    calc
      (ε / L) * |y - x| < (ε / L) * L := mul_lt_mul_of_pos_left h1 (div_pos hε hL)
      _ = ε := div_mul_cancel₀ ε hL.ne'
  exact lt_of_le_of_lt hbound hlt

private lemma continuous_inner_v_heron (x y z : ℝ) :
    Continuous (fun u => ∫ v in x..y, OMA.S_mo_277035.heron u v z) :=
  continuous_intervalIntegral
    (heron_continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))

private lemma continuous_outer_vw_heron (x y : ℝ) :
    Continuous (fun u => ∫ v in x..y, ∫ w in x..y, OMA.S_mo_277035.heron u v w) := by
  have hcont_uv : Continuous (Function.uncurry fun u v => ∫ w in x..y, OMA.S_mo_277035.heron u v w) :=
    continuous_inner_w x y
  exact continuous_intervalIntegral hcont_uv

private lemma cubeH_scale {n t : ℝ} (ht : 0 < t) :
    cubeH (1 / t) (n / t) = (t ^ 5)⁻¹ * cubeH 1 n := by
  have ht_ne : t ≠ 0 := ht.ne'
  have ht1 : t * (1 / t) = 1 := mul_div_cancel₀ 1 ht_ne
  have htn : t * (n / t) = n := mul_div_cancel₀ n ht_ne
  have hscale_1d : ∀ f : ℝ → ℝ,
      ∫ x in (1 : ℝ)..n, f x = t * ∫ y in (1 / t)..(n / t), f (t * y) := by
    intro f
    have hc := intervalIntegral.integral_comp_mul_left f ht_ne (a := 1 / t) (b := n / t)
    rw [ht1, htn] at hc
    rw [hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
  have h1 : cubeH 1 n = t ^ 5 * cubeH (1 / t) (n / t) := by
    unfold cubeH boxJ
    have houter := hscale_1d fun u => ∫ v in (1 : ℝ)..n, ∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron u v w
    have hmid : ∀ u, (∫ v in (1 : ℝ)..n, ∫ w in (1 : ℝ)..n,
        OMA.S_mo_277035.heron (t * u) v w) =
        t ^ 4 * ∫ v in (1 / t)..(n / t), ∫ w in (1 / t)..(n / t),
          OMA.S_mo_277035.heron u v w := by
      intro u
      have hm1 := hscale_1d fun v => ∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron (t * u) v w
      have hin : ∀ v, (∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron (t * u) (t * v) w) =
          t ^ 3 * ∫ w in (1 / t)..(n / t), OMA.S_mo_277035.heron u v w := by
        intro v
        have hw1 := hscale_1d fun w => OMA.S_mo_277035.heron (t * u) (t * v) w
        have hsm : (fun w => OMA.S_mo_277035.heron (t * u) (t * v) (t * w)) =
            (fun w => t ^ 2 * OMA.S_mo_277035.heron u v w) := by
          ext w; exact heron_smul ht.le u v w
        rw [hw1, hsm, intervalIntegral.integral_const_mul]
        ring
      rw [hm1]
      simp_rw [hin, intervalIntegral.integral_const_mul]
      ring
    rw [houter]
    simp_rw [hmid, intervalIntegral.integral_const_mul]
    ring
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 5 ht_ne), one_mul]

private lemma integral_diff_split {a b c d : ℝ} {f : ℝ → ℝ}
    (h1 : IntervalIntegrable f volume c a) (h2 : IntervalIntegrable f volume a b)
    (h3 : IntervalIntegrable f volume c d) (h4 : IntervalIntegrable f volume d b) :
    (∫ x in c..d, f x) - (∫ x in a..b, f x) = (∫ x in b..d, f x) - (∫ x in a..c, f x) := by
  have hs1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals h3 h4
  have hsym : ∫ x in c..a, f x = -∫ x in a..c, f x := intervalIntegral.integral_symm a c
  have hsym2 : ∫ x in d..b, f x = -∫ x in b..d, f x := intervalIntegral.integral_symm b d
  linarith

private lemma continuous_diff_split (a b c d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in c..d, f x) - (∫ x in a..b, f x) = (∫ x in b..d, f x) - (∫ x in a..c, f x) :=
  integral_diff_split (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma boxJ_swap23 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    boxJ x₁ y₁ x₂ y₂ x₃ y₃ = boxJ x₁ y₁ x₃ y₃ x₂ y₂ := by
  unfold boxJ
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hcont : Continuous (Function.uncurry fun v w => OMA.S_mo_277035.heron u v w) :=
    heron_continuous.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  let B := max (max |x₂| |y₂|) (max |x₃| |y₃|) + |u|
  have hB : 0 ≤ B := by positivity
  have mem_bound : ∀ {a b t : ℝ}, t ∈ Set.uIcc a b → |t| ≤ max |a| |b| := by
    intro a b t ht
    rcases le_total a b with h | h
    · rw [Set.uIcc_of_le h] at ht
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|, ht.1, ht.2]
    · rw [Set.uIcc_of_ge h] at ht
      rw [abs_le]; constructor <;> linarith [neg_abs_le b, le_abs_self a, le_max_left |a| |b|, le_max_right |a| |b|, ht.1, ht.2]
  have hswap := interval_swap_gen x₂ y₂ x₃ y₃ (fun v w => OMA.S_mo_277035.heron u v w)
    hcont.measurable ⟨3 * B ^ 2, fun v hv w hw => ?_⟩
  · rw [hswap]
    refine intervalIntegral.integral_congr fun v _ => ?_
    exact intervalIntegral.integral_congr fun w _ => heron_comm23 u w v
  · have hv_le : |v| ≤ B := by
      have h1 := mem_bound (Set.uIoc_subset_uIcc hv)
      have h2 : max |x₂| |y₂| ≤ B := by
        dsimp [B]
        linarith [le_max_left (max |x₂| |y₂|) (max |x₃| |y₃|), abs_nonneg u]
      exact h1.trans h2
    have hw_le : |w| ≤ B := by
      have h1 := mem_bound (Set.uIoc_subset_uIcc hw)
      have h2 : max |x₃| |y₃| ≤ B := by
        dsimp [B]
        linarith [le_max_right (max |x₂| |y₂|) (max |x₃| |y₃|), abs_nonneg u]
      exact h1.trans h2
    have hbu : |u| ≤ B := by
      dsimp [B]
      linarith [le_max_left (max |x₂| |y₂|) (max |x₃| |y₃|), abs_nonneg x₂, le_max_left |x₂| |y₂|]
    rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
    exact heron_abs_bound hB hbu hv_le hw_le

private lemma boxJ_swap12 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    boxJ x₁ y₁ x₂ y₂ x₃ y₃ = boxJ x₂ y₂ x₁ y₁ x₃ y₃ := by
  unfold boxJ
  have hcont := continuous_inner_w x₃ y₃
  let B := max (max |x₁| |y₁|) (max |x₂| |y₂|) + max |x₃| |y₃|
  have hB : 0 ≤ B := by positivity
  have hswap := interval_swap_gen x₁ y₁ x₂ y₂ (fun u v => ∫ w in x₃..y₃, OMA.S_mo_277035.heron u v w)
    hcont.measurable ⟨3 * B ^ 2 * |y₃ - x₃|, fun u hu v hv => ?_⟩
  · rw [hswap]
    refine intervalIntegral.integral_congr fun v _ => ?_
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact intervalIntegral.integral_congr fun w _ => heron_comm12 u v w
  · have hiu : IntervalIntegrable (fun w => OMA.S_mo_277035.heron u v w) volume x₃ y₃ :=
      Continuous.intervalIntegrable
        (heron_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) x₃ y₃
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
    have huu := Set.uIoc_subset_uIcc hu
    have hvv := Set.uIoc_subset_uIcc hv
    have hww := Set.uIoc_subset_uIcc hw
    have mem_bound : ∀ {a b t : ℝ}, t ∈ Set.uIcc a b → |t| ≤ max |a| |b| := by
      intro a b t ht
      rcases le_total a b with h | h
      · rw [Set.uIcc_of_le h] at ht
        rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|, ht.1, ht.2]
      · rw [Set.uIcc_of_ge h] at ht
        rw [abs_le]; constructor <;> linarith [neg_abs_le b, le_abs_self a, le_max_left |a| |b|, le_max_right |a| |b|, ht.1, ht.2]
    have hub : |u| ≤ B := by dsimp [B]; linarith [mem_bound huu, le_max_left (max |x₁| |y₁|) (max |x₂| |y₂|), abs_nonneg x₃, le_max_left |x₃| |y₃|]
    have hvb : |v| ≤ B := by dsimp [B]; linarith [mem_bound hvv, le_max_right (max |x₁| |y₁|) (max |x₂| |y₂|), abs_nonneg x₃, le_max_left |x₃| |y₃|]
    have hwb : |w| ≤ B := by dsimp [B]; linarith [mem_bound hww, abs_nonneg x₁, le_max_left |x₁| |y₁|, le_max_left (max |x₁| |y₁|) (max |x₂| |y₂|)]
    rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
    exact heron_abs_bound hB hub hvb hwb

private lemma five_mul_triple_eq {n : ℝ} (hn : 1 < n) :
    5 * cubeH 1 n = 3 * (n * OMA.S_mo_277035.face n n - OMA.S_mo_277035.face n 1) := by
  have hd_scale : HasDerivAt (fun t : ℝ => (t ^ 5)⁻¹ * cubeH 1 n) (-5 * cubeH 1 n) 1 := by
    have hinv : HasDerivAt (fun t : ℝ => (t ^ 5)⁻¹) (-5) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hEq : slope (fun t : ℝ => (t ^ 5)⁻¹) 1 =ᶠ[nhdsWithin 1 {1}ᶜ]
          fun t => -(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) / t ^ 5 := by
        have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
        rw [slope_def_field]
        field_simp [ht0, ht1]
        ring
      have hlim : Filter.Tendsto (fun t : ℝ => -(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) / t ^ 5)
          (nhdsWithin 1 {1}ᶜ) (nhds (-5)) := by
        have hc : ContinuousAt (fun t : ℝ => -(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) / t ^ 5) 1 := by
          refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
        have hc' : Filter.Tendsto (fun t : ℝ => -(t ^ 4 + t ^ 3 + t ^ 2 + t + 1) / t ^ 5)
            (nhds 1) (nhds (-5)) := by
          convert hc.tendsto using 2
          norm_num
        exact hc'.mono_left nhdsWithin_le_nhds
      exact hlim.congr' hEq.symm
    exact (hinv.mul_const (cubeH 1 n)).congr_deriv rfl
  let Φ := slicePhi 1 n
  have hΦ_cont : Continuous Φ := slicePhi_continuous 1 n
  have hderiv_n : HasDerivAt (fun t => ∫ u in n..(n / t), Φ u) (-n * Φ n) 1 := by
    have hftc : HasDerivAt (fun y => ∫ u in n..y, Φ u) (Φ n) n :=
      intervalIntegral.integral_hasDerivAt_right (hΦ_cont.intervalIntegrable _ _)
        hΦ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hΦ_cont.continuousAt
    have hdiv : HasDerivAt (fun t : ℝ => n / t) (-n) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hEq : slope (fun t : ℝ => n / t) 1 =ᶠ[nhdsWithin 1 {1}ᶜ] fun t => -n / t := by
        have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
        rw [slope_def_field]
        field_simp [ht0, ht1]
        ring
      have hlim : Filter.Tendsto (fun t : ℝ => -n / t) (nhdsWithin 1 {1}ᶜ) (nhds (-n)) := by
        have hc : ContinuousAt (fun t : ℝ => -n / t) 1 :=
          ContinuousAt.div (by fun_prop) continuousAt_id (by norm_num)
        have hc' : Filter.Tendsto (fun t : ℝ => -n / t) (nhds 1) (nhds (-n)) := by
          simpa using hc.tendsto
        exact hc'.mono_left nhdsWithin_le_nhds
      exact hlim.congr' hEq.symm
    have hftc' : HasDerivAt (fun y => ∫ u in n..y, Φ u) (Φ n) (n / 1) := by rwa [div_one]
    exact (hftc'.comp 1 hdiv).congr_deriv (by ring)
  have hderiv_1 : HasDerivAt (fun t => ∫ u in (1 : ℝ)..(1 / t), Φ u) (-Φ 1) 1 := by
    have hftc : HasDerivAt (fun y => ∫ u in (1 : ℝ)..y, Φ u) (Φ 1) (1 / 1) := by
      rw [div_one]
      exact intervalIntegral.integral_hasDerivAt_right (hΦ_cont.intervalIntegrable _ _)
        hΦ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hΦ_cont.continuousAt
    have hdiv : HasDerivAt (fun t : ℝ => (1 : ℝ) / t) (-1) 1 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hEq : slope (fun t : ℝ => (1 : ℝ) / t) 1 =ᶠ[nhdsWithin 1 {1}ᶜ] fun t => -(1 : ℝ) / t := by
        have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
        rw [slope_def_field]
        field_simp [ht0, ht1]
        ring
      have hlim : Filter.Tendsto (fun t : ℝ => -(1 : ℝ) / t) (nhdsWithin 1 {1}ᶜ) (nhds (-1)) := by
        have hc : ContinuousAt (fun t : ℝ => -(1 : ℝ) / t) 1 :=
          ContinuousAt.div (by fun_prop) continuousAt_id (by norm_num)
        have hc' : Filter.Tendsto (fun t : ℝ => -(1 : ℝ) / t) (nhds 1) (nhds (-1)) := by
          simpa using hc.tendsto
        exact hc'.mono_left nhdsWithin_le_nhds
      exact hlim.congr' hEq.symm
    exact (hftc.comp 1 hdiv).congr_deriv (by ring)
  let main : ℝ → ℝ := fun t =>
    3 * ((∫ u in n..(n / t), Φ u) - (∫ u in (1 : ℝ)..(1 / t), Φ u))
  have hd_main : HasDerivAt main (3 * (-n * Φ n - (-Φ 1))) 1 :=
    (hderiv_n.sub hderiv_1).const_mul 3
  let R : ℝ → ℝ := fun t => cubeH (1 / t) (n / t) - cubeH 1 n - main t
  have hR_bound : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 2,
      ‖R t‖ ≤ 2 * (3 * n * (12 * n ^ 2) * (2 * (n + 1)) ^ 2) * (t - 1) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ha0 : 0 ≤ 1 / t := by positivity
    have ha2n : 1 / t ≤ 2 * n := by
      have : 1 / t ≤ 2 := by rw [div_le_iff₀ ht_pos]; linarith [ht.1]
      linarith
    have hb0 : 0 ≤ n / t := by positivity
    have hb2n : n / t ≤ 2 * n := by rw [div_le_iff₀ ht_pos]; nlinarith [ht.1, hn]
    have hab : 1 / t ≤ n / t := div_le_div_of_nonneg_right hn.le ht_pos.le
    let M : ℝ := 12 * n ^ 2
    have hM0 : 0 ≤ M := by positivity
    have hheron_M : ∀ x y z : ℝ, x ∈ Set.Icc 0 (2 * n) → y ∈ Set.Icc 0 (2 * n) →
        z ∈ Set.Icc 0 (2 * n) → ‖OMA.S_mo_277035.heron x y z‖ ≤ M := by
      intro x y z hx hy hz
      rw [Real.norm_eq_abs, abs_of_nonneg (heron_nonneg _ _ _)]
      calc
        OMA.S_mo_277035.heron x y z ≤ 3 * (2 * n) ^ 2 :=
          heron_le_bound (by linarith) hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
        _ = M := by dsimp [M]; ring
    have hdiff_ab : |n / t - n| + |1 / t - 1| ≤ 2 * (n + 1) * |t - 1| := by
      have hnt : n / t - n = -n * (t - 1) / t := by field_simp [ht_pos.ne']; ring
      have h1t : 1 / t - 1 = -(t - 1) / t := by field_simp [ht_pos.ne']; ring
      rw [hnt, h1t, abs_div, abs_div, abs_mul, abs_neg, abs_neg, abs_of_nonneg (by linarith),
        abs_of_pos ht_pos]
      have h1 : n * |t - 1| / t ≤ 2 * n * |t - 1| := by
        rw [div_le_iff₀ ht_pos]
        have h12 : 1 ≤ 2 * t := by linarith [ht.1]
        calc
          n * |t - 1| = (n * |t - 1|) * 1 := by ring
          _ ≤ (n * |t - 1|) * (2 * t) := mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = 2 * n * |t - 1| * t := by ring
      have h2 : |t - 1| / t ≤ 2 * |t - 1| := by
        rw [div_le_iff₀ ht_pos]
        nlinarith [ht.1, abs_nonneg (t - 1)]
      linarith
    have hPhi_diff : ∀ z ∈ Set.Icc 0 (2 * n),
        ‖slicePhi (1 / t) (n / t) z - Φ z‖ ≤ 3 * n * M * (|n / t - n| + |1 / t - 1|) := by
      intro z hz
      let a := 1 / t
      let b := n / t
      have ha_mem : ∀ x ∈ Set.uIcc 1 n, x ∈ Set.Icc 0 (2 * n) := fun x hx => by
        rw [Set.uIcc_of_le hn.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hab_mem : ∀ x ∈ Set.uIcc a b, x ∈ Set.Icc 0 (2 * n) := fun x hx => by
        rw [Set.uIcc_of_le hab] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hinner_diff : ∀ u ∈ Set.uIcc 1 n,
          ‖(∫ v in a..b, OMA.S_mo_277035.heron u v z) -
            (∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z)‖ ≤ M * (|b - n| + |a - 1|) := by
        intro u hu
        have hc : Continuous (fun v => OMA.S_mo_277035.heron u v z) :=
          heron_continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        rw [continuous_diff_split 1 n a b hc]
        have hb1 : ‖∫ v in n..b, OMA.S_mo_277035.heron u v z‖ ≤ M * |b - n| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
          have hv' := Set.uIoc_subset_uIcc hv
          have hv_mem : v ∈ Set.Icc 0 (2 * n) := by
            rcases le_total n b with hnb | hbn
            · rw [Set.uIcc_of_le hnb] at hv'; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
            · rw [Set.uIcc_of_ge hbn] at hv'; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
          exact hheron_M u v z (ha_mem u hu) hv_mem hz
        have hb2 : ‖∫ v in (1 : ℝ)..a, OMA.S_mo_277035.heron u v z‖ ≤ M * |a - 1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
          have hv' := Set.uIoc_subset_uIcc hv
          have hv_mem : v ∈ Set.Icc 0 (2 * n) := by
            rcases le_total 1 a with h1a | ha1
            · rw [Set.uIcc_of_le h1a] at hv'; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
            · rw [Set.uIcc_of_ge ha1] at hv'; exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
          exact hheron_M u v z (ha_mem u hu) hv_mem hz
        calc
          ‖(∫ v in n..b, OMA.S_mo_277035.heron u v z) -
              (∫ v in (1 : ℝ)..a, OMA.S_mo_277035.heron u v z)‖
              ≤ ‖∫ v in n..b, OMA.S_mo_277035.heron u v z‖ +
                  ‖∫ v in (1 : ℝ)..a, OMA.S_mo_277035.heron u v z‖ := norm_sub_le _ _
          _ ≤ M * |b - n| + M * |a - 1| := add_le_add hb1 hb2
          _ = M * (|b - n| + |a - 1|) := by ring
      have hpart1 : ‖(∫ u in a..b, ∫ v in a..b, OMA.S_mo_277035.heron u v z) -
          (∫ u in (1 : ℝ)..n, ∫ v in a..b, OMA.S_mo_277035.heron u v z)‖ ≤
          2 * n * M * (|b - n| + |a - 1|) := by
        have hc : Continuous (fun u => ∫ v in a..b, OMA.S_mo_277035.heron u v z) :=
          continuous_inner_v_heron a b z
        rw [continuous_diff_split 1 n a b hc]
        have h2M : ∀ u ∈ Set.Icc 0 (2 * n),
            ‖∫ v in a..b, OMA.S_mo_277035.heron u v z‖ ≤ 2 * n * M := by
          intro u hu
          calc
            ‖∫ v in a..b, OMA.S_mo_277035.heron u v z‖ ≤ M * |b - a| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
                hheron_M u v z hu (hab_mem v (Set.uIoc_subset_uIcc hv)) hz
            _ ≤ M * (2 * n) := by
              gcongr
              rw [abs_of_nonneg (by linarith)]
              linarith
            _ = 2 * n * M := by ring
        have hb1 : ‖∫ u in n..b, ∫ v in a..b, OMA.S_mo_277035.heron u v z‖ ≤ (2 * n * M) * |b - n| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          have hu' := Set.uIoc_subset_uIcc hu
          rcases le_total n b with hnb | hbn
          · rw [Set.uIcc_of_le hnb] at hu'; exact h2M u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
          · rw [Set.uIcc_of_ge hbn] at hu'; exact h2M u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        have hb2 : ‖∫ u in (1 : ℝ)..a, ∫ v in a..b, OMA.S_mo_277035.heron u v z‖ ≤
            (2 * n * M) * |a - 1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          have hu' := Set.uIoc_subset_uIcc hu
          rcases le_total 1 a with h1a | ha1
          · rw [Set.uIcc_of_le h1a] at hu'; exact h2M u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
          · rw [Set.uIcc_of_ge ha1] at hu'; exact h2M u ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        calc
          ‖_‖ ≤ (2 * n * M) * |b - n| + (2 * n * M) * |a - 1| := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
          _ = 2 * n * M * (|b - n| + |a - 1|) := by ring
      have hpart2 : ‖(∫ u in (1 : ℝ)..n, ∫ v in a..b, OMA.S_mo_277035.heron u v z) -
          (∫ u in (1 : ℝ)..n, ∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z)‖ ≤
          n * M * (|b - n| + |a - 1|) := by
        have hi1 : IntervalIntegrable (fun u => ∫ v in a..b, OMA.S_mo_277035.heron u v z)
            volume 1 n := (continuous_inner_v_heron a b z).intervalIntegrable 1 n
        have hi2 : IntervalIntegrable (fun u => ∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z)
            volume 1 n := (continuous_inner_v_heron 1 n z).intervalIntegrable 1 n
        rw [← intervalIntegral.integral_sub hi1 hi2]
        calc
          ‖∫ u in (1 : ℝ)..n, ((∫ v in a..b, OMA.S_mo_277035.heron u v z) -
              (∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z))‖
              ≤ (M * (|b - n| + |a - 1|)) * |n - 1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
              hinner_diff u (Set.uIoc_subset_uIcc hu)
          _ ≤ (M * (|b - n| + |a - 1|)) * n := by
            have h1 : |n - 1| ≤ n := by rw [abs_of_nonneg (by linarith)]; linarith
            have hmpos : 0 ≤ M * (|b - n| + |a - 1|) := by positivity
            exact mul_le_mul_of_nonneg_left h1 hmpos
          _ = n * M * (|b - n| + |a - 1|) := by ring
      have hsplit_Phi : slicePhi a b z - Φ z =
          ((∫ u in a..b, ∫ v in a..b, OMA.S_mo_277035.heron u v z) -
            (∫ u in (1 : ℝ)..n, ∫ v in a..b, OMA.S_mo_277035.heron u v z)) +
          ((∫ u in (1 : ℝ)..n, ∫ v in a..b, OMA.S_mo_277035.heron u v z) -
            (∫ u in (1 : ℝ)..n, ∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z)) := by
        dsimp [Φ, slicePhi]; ring
      rw [hsplit_Phi]
      calc
        ‖_‖ ≤ 2 * n * M * (|b - n| + |a - 1|) + n * M * (|b - n| + |a - 1|) :=
          (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
        _ = 3 * n * M * (|b - n| + |a - 1|) := by ring
    have hPsi_diff : ∀ z ∈ Set.Icc 0 (2 * n),
        ‖slicePsi 1 n (1 / t) (n / t) z - Φ z‖ ≤ 3 * n * M * (|n / t - n| + |1 / t - 1|) := by
      intro z hz
      let a := 1 / t
      let b := n / t
      have ha_mem : ∀ x ∈ Set.uIcc 1 n, x ∈ Set.Icc 0 (2 * n) := fun x hx => by
        rw [Set.uIcc_of_le hn.le] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hinner_diff : ∀ u ∈ Set.uIcc 1 n,
          ‖(∫ w in a..b, OMA.S_mo_277035.heron u z w) -
            (∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron u w z)‖ ≤ M * (|b - n| + |a - 1|) := by
        intro u hu
        have hcomm : ∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron u w z =
            ∫ w in (1 : ℝ)..n, OMA.S_mo_277035.heron u z w :=
          intervalIntegral.integral_congr fun w _ => heron_comm23 u w z
        rw [hcomm]
        have hc : Continuous (fun w => OMA.S_mo_277035.heron u z w) :=
          heron_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        rw [continuous_diff_split 1 n a b hc]
        have hb1 : ‖∫ w in n..b, OMA.S_mo_277035.heron u z w‖ ≤ M * |b - n| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
          have hw' := Set.uIoc_subset_uIcc hw
          have hw_mem : w ∈ Set.Icc 0 (2 * n) := by
            rcases le_total n b with hnb | hbn
            · rw [Set.uIcc_of_le hnb] at hw'; exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
            · rw [Set.uIcc_of_ge hbn] at hw'; exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
          exact hheron_M u z w (ha_mem u hu) hz hw_mem
        have hb2 : ‖∫ w in (1 : ℝ)..a, OMA.S_mo_277035.heron u z w‖ ≤ M * |a - 1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
          have hw' := Set.uIoc_subset_uIcc hw
          have hw_mem : w ∈ Set.Icc 0 (2 * n) := by
            rcases le_total 1 a with h1a | ha1
            · rw [Set.uIcc_of_le h1a] at hw'; exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
            · rw [Set.uIcc_of_ge ha1] at hw'; exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
          exact hheron_M u z w (ha_mem u hu) hz hw_mem
        calc
          ‖_‖ ≤ M * |b - n| + M * |a - 1| := (norm_sub_le _ _).trans (add_le_add hb1 hb2)
          _ = M * (|b - n| + |a - 1|) := by ring
      have hcont_Psi : Continuous (fun u => ∫ w in a..b, OMA.S_mo_277035.heron u z w) :=
        continuous_intervalIntegral
          (heron_continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      have hi1 : IntervalIntegrable (fun u => ∫ w in a..b, OMA.S_mo_277035.heron u z w)
          volume 1 n := hcont_Psi.intervalIntegrable 1 n
      have hi2 : IntervalIntegrable (fun u => ∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z)
          volume 1 n := (continuous_inner_v_heron 1 n z).intervalIntegrable 1 n
      unfold slicePsi Φ slicePhi
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc
        ‖∫ u in (1 : ℝ)..n, ((∫ w in a..b, OMA.S_mo_277035.heron u z w) -
            (∫ v in (1 : ℝ)..n, OMA.S_mo_277035.heron u v z))‖
            ≤ (M * (|b - n| + |a - 1|)) * |n - 1| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
            hinner_diff u (Set.uIoc_subset_uIcc hu)
        _ ≤ 3 * n * M * (|b - n| + |a - 1|) := by
          have h1 : |n - 1| ≤ 3 * n := by rw [abs_of_nonneg (by linarith)]; linarith
          have hmpos : 0 ≤ M * (|b - n| + |a - 1|) := by positivity
          calc
            (M * (|b - n| + |a - 1|)) * |n - 1| ≤ (M * (|b - n| + |a - 1|)) * (3 * n) :=
              mul_le_mul_of_nonneg_left h1 hmpos
            _ = 3 * n * M * (|b - n| + |a - 1|) := by ring
    let a := 1 / t
    let b := n / t
    have hT1 : boxJ a b a b a b - boxJ 1 n a b a b =
        (∫ u in n..b, slicePhi a b u) - (∫ u in (1 : ℝ)..a, slicePhi a b u) := by
      have hcomm : ∀ u, (∫ v in a..b, ∫ w in a..b, OMA.S_mo_277035.heron u v w) = slicePhi a b u := by
        intro u
        unfold slicePhi
        refine intervalIntegral.integral_congr fun v _ => ?_
        exact intervalIntegral.integral_congr fun w _ => (heron_comm12 u v w).trans (heron_comm23 v u w)
      unfold boxJ
      simp_rw [hcomm]
      exact continuous_diff_split 1 n a b (slicePhi_continuous a b)
    have hT2 : boxJ 1 n a b a b - boxJ 1 n 1 n a b =
        (∫ v in n..b, slicePsi 1 n a b v) - (∫ v in (1 : ℝ)..a, slicePsi 1 n a b v) := by
      rw [boxJ_swap12 1 n a b a b, boxJ_swap12 1 n 1 n a b]
      have hcomm1 : boxJ a b 1 n a b = ∫ v in a..b, slicePsi 1 n a b v := by
        unfold boxJ slicePsi
        refine intervalIntegral.integral_congr fun v _ => ?_
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact intervalIntegral.integral_congr fun w _ => heron_comm12 v u w
      have hcomm2 : boxJ 1 n 1 n a b = ∫ v in (1 : ℝ)..n, slicePsi 1 n a b v := by
        unfold boxJ slicePsi
        refine intervalIntegral.integral_congr fun v _ => ?_
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact intervalIntegral.integral_congr fun w _ => heron_comm12 v u w
      rw [hcomm1, hcomm2]
      have hcont_psi : Continuous (slicePsi 1 n a b) := by
        have hc : Continuous (Function.uncurry fun v u => ∫ w in a..b, OMA.S_mo_277035.heron u v w) :=
          (continuous_inner_w a b).comp (continuous_snd.prodMk continuous_fst)
        exact continuous_intervalIntegral hc
      exact continuous_diff_split 1 n a b hcont_psi
    have hT3 : boxJ 1 n 1 n a b - boxJ 1 n 1 n 1 n =
        (∫ w in n..b, Φ w) - (∫ w in (1 : ℝ)..a, Φ w) := by
      rw [boxJ_swap23 1 n 1 n a b, boxJ_swap12 1 n a b 1 n,
        boxJ_swap23 1 n 1 n 1 n, boxJ_swap12 1 n 1 n 1 n]
      have hcomm1 : boxJ a b 1 n 1 n = ∫ w in a..b, Φ w := by
        unfold boxJ Φ slicePhi
        refine intervalIntegral.integral_congr fun w _ => ?_
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact intervalIntegral.integral_congr fun v _ => (heron_comm12 w u v).trans (heron_comm23 u w v)
      have hcomm2 : boxJ 1 n 1 n 1 n = ∫ w in (1 : ℝ)..n, Φ w := by
        unfold boxJ Φ slicePhi
        refine intervalIntegral.integral_congr fun w _ => ?_
        refine intervalIntegral.integral_congr fun u _ => ?_
        exact intervalIntegral.integral_congr fun v _ => (heron_comm12 w u v).trans (heron_comm23 u w v)
      rw [hcomm1, hcomm2]
      exact continuous_diff_split 1 n a b hΦ_cont
    have hR_split : R t =
        ((∫ u in n..b, (slicePhi a b u - Φ u)) - (∫ u in (1 : ℝ)..a, (slicePhi a b u - Φ u))) +
        ((∫ v in n..b, (slicePsi 1 n a b v - Φ v)) - (∫ v in (1 : ℝ)..a, (slicePsi 1 n a b v - Φ v))) := by
      have htot : cubeH a b - cubeH 1 n =
          (boxJ a b a b a b - boxJ 1 n a b a b) +
          (boxJ 1 n a b a b - boxJ 1 n 1 n a b) +
          (boxJ 1 n 1 n a b - boxJ 1 n 1 n 1 n) := by
        unfold cubeH; ring
      have hc1 : IntervalIntegrable (slicePhi a b) volume n b := (slicePhi_continuous a b).intervalIntegrable _ _
      have hc2 : IntervalIntegrable Φ volume n b := hΦ_cont.intervalIntegrable _ _
      have hc3 : IntervalIntegrable (slicePhi a b) volume 1 a := (slicePhi_continuous a b).intervalIntegrable _ _
      have hc4 : IntervalIntegrable Φ volume 1 a := hΦ_cont.intervalIntegrable _ _
      have hcont_psi : Continuous (slicePsi 1 n a b) :=
        continuous_intervalIntegral ((continuous_inner_w a b).comp (continuous_snd.prodMk continuous_fst))
      have hp1 : IntervalIntegrable (slicePsi 1 n a b) volume n b := hcont_psi.intervalIntegrable n b
      have hp2 : IntervalIntegrable (slicePsi 1 n a b) volume 1 a := hcont_psi.intervalIntegrable 1 a
      dsimp [R, main]
      rw [htot, hT1, hT2, hT3]
      rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_sub hc3 hc4,
        intervalIntegral.integral_sub hp1 hc2, intervalIntegral.integral_sub hp2 hc4]
      ring
    have hbound_pair : ∀ (F : ℝ → ℝ), Continuous F →
        (∀ z ∈ Set.Icc 0 (2 * n), ‖F z - Φ z‖ ≤ 3 * n * M * (|b - n| + |a - 1|)) →
        ‖(∫ u in n..b, (F u - Φ u)) - (∫ u in (1 : ℝ)..a, (F u - Φ u))‖ ≤
          3 * n * M * (|b - n| + |a - 1|) ^ 2 := by
      intro F hF hFb
      have hb1 : ‖∫ u in n..b, (F u - Φ u)‖ ≤ (3 * n * M * (|b - n| + |a - 1|)) * |b - n| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have hu' := Set.uIoc_subset_uIcc hu
        refine hFb u ?_
        rcases le_total n b with hnb | hbn
        · rw [Set.uIcc_of_le hnb] at hu'; exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        · rw [Set.uIcc_of_ge hbn] at hu'; exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      have hb2 : ‖∫ u in (1 : ℝ)..a, (F u - Φ u)‖ ≤ (3 * n * M * (|b - n| + |a - 1|)) * |a - 1| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have hu' := Set.uIoc_subset_uIcc hu
        refine hFb u ?_
        rcases le_total 1 a with h1a | ha1
        · rw [Set.uIcc_of_le h1a] at hu'; exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        · rw [Set.uIcc_of_ge ha1] at hu'; exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      calc
        ‖_‖ ≤ (3 * n * M * (|b - n| + |a - 1|)) * |b - n| +
            (3 * n * M * (|b - n| + |a - 1|)) * |a - 1| :=
          (norm_sub_le _ _).trans (add_le_add hb1 hb2)
        _ = 3 * n * M * (|b - n| + |a - 1|) ^ 2 := by ring
    have hcont_psi : Continuous (slicePsi 1 n a b) :=
      continuous_intervalIntegral ((continuous_inner_w a b).comp (continuous_snd.prodMk continuous_fst))
    have hbA := hbound_pair (slicePhi a b) (slicePhi_continuous a b) hPhi_diff
    have hbB := hbound_pair (slicePsi 1 n a b) hcont_psi hPsi_diff
    rw [hR_split]
    have hsq : (|b - n| + |a - 1|) ^ 2 ≤ (2 * (n + 1)) ^ 2 * (t - 1) ^ 2 := by
      have hh : (|b - n| + |a - 1|) ^ 2 ≤ (2 * (n + 1) * |t - 1|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff_ab 2
      simpa [mul_pow, sq_abs] using hh
    calc
      ‖_‖ ≤ 3 * n * M * (|b - n| + |a - 1|) ^ 2 + 3 * n * M * (|b - n| + |a - 1|) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hbA hbB)
      _ = 2 * (3 * n * M * (|b - n| + |a - 1|) ^ 2) := by ring
      _ ≤ 2 * (3 * n * M * ((2 * (n + 1)) ^ 2 * (t - 1) ^ 2)) := by
        gcongr
      _ = 2 * (3 * n * (12 * n ^ 2) * (2 * (n + 1)) ^ 2) * (t - 1) ^ 2 := by dsimp [M]; ring
  have hd_R : HasDerivAt R 0 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hR1 : R 1 = 0 := by
      dsimp [R, main]
      simp
    let K : ℝ := 2 * (3 * n * (12 * n ^ 2) * (2 * (n + 1)) ^ 2)
    have hK_nn : 0 ≤ K := by positivity
    have hlim : Filter.Tendsto (fun t : ℝ => K * |t - 1|) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => K * |t - 1|) (nhds 1) (nhds (K * |(1 : ℝ) - 1|)) :=
        Continuous.continuousAt (by fun_prop)
      simp only [sub_self, abs_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht hne
    have ht_ne : t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
    rw [slope_def_field, hR1, sub_zero, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
      div_le_iff₀ (abs_pos.mpr ht_ne)]
    have hRt := hR_bound t ⟨ht.1.le, ht.2.le⟩
    calc
      |R t| ≤ K * (t - 1) ^ 2 := by simpa [Real.norm_eq_abs] using hRt
      _ = K * |t - 1| * |t - 1| := by rw [← sq_abs, sq]; ring
  have hd_H : HasDerivAt (fun t => cubeH (1 / t) (n / t)) (3 * (-n * Φ n - (-Φ 1))) 1 := by
    have hEq : (fun t => cubeH (1 / t) (n / t)) = (fun t => R t + main t + cubeH 1 n) := by
      ext t; dsimp [R]; ring
    rw [hEq]
    simpa using (hd_R.add hd_main).add_const (cubeH 1 n)
  have hmatch : ∀ᶠ t in nhds (1 : ℝ), cubeH (1 / t) (n / t) = (t ^ 5)⁻¹ * cubeH 1 n := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := Ioi_mem_nhds one_pos
    filter_upwards [hmem] with t ht
    exact cubeH_scale ht
  have hd_H' : HasDerivAt (fun t => cubeH (1 / t) (n / t)) (-5 * cubeH 1 n) 1 :=
    hd_scale.congr_of_eventuallyEq hmatch
  have heq := hd_H'.unique hd_H
  have hfn : Φ n = OMA.S_mo_277035.face n n :=
    (face_eq hn hn.le le_rfl).symm
  have hf1 : Φ 1 = OMA.S_mo_277035.face n 1 :=
    (face_eq hn le_rfl hn.le).symm
  rw [hfn, hf1] at heq
  linarith

end

end OMA.P_mo_277035

/-- Evaluates the conditional expected area of three uniform lengths in `[1, n]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_277035.main := by
  intro n hn
  unfold OMA.S_mo_277035.expected OMA.S_mo_277035.answer
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · simp only [↓reduceIte]
    unfold OMA.S_mo_277035.heron
    norm_num
  · have hne1 : n ≠ 1 := ne_of_gt hn_gt
    simp only [hne1, ↓reduceIte]
    rw [OMA.P_mo_277035.triangleMass_eq hn_gt]
    have h5 := OMA.P_mo_277035.five_mul_triple_eq hn_gt
    change OMA.P_mo_277035.cubeH 1 n / OMA.S_mo_277035.massFormula n =
      3 * (n * OMA.S_mo_277035.face n n - OMA.S_mo_277035.face n 1) /
        (5 * OMA.S_mo_277035.massFormula n)
    have hm_pos := (OMA.P_mo_277035.massFormula_pos hn_gt).ne'
    field_simp [hm_pos]
    linarith [h5]
