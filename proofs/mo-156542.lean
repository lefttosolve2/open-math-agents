import OMAStatements.S_mo_156542
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Disproof of MathOverflow 156542 (Almost a Green formula)

We prove that for every dimension `n >= 1`, the half-space integration-by-parts formula on
`Omega = R^{n-1} x (0, +infty)` fails to extend to `H^{1/2}((0, +infty), L^2(R^{n-1}))`:
neither the boundary trace `v |-> v(., 0)` in `L^2(R^{n-1})` nor the normal-derivative
pairing `v |-> integral_Omega (d_{x_n} v, v) * phi` extends continuously from
`C_c^infty(closure Omega)` to `H^{1/2}((0, +infty), L^2(R^{n-1}))`.

Explicitly, for `M >= 1` we form the smooth compactly supported logarithmic boundary cutoff
`logCutoff M t = smoothTransition ((-log t - M) / M)` for `t > 0` and `1` for `t <= 0`,
which equals `1` on `(-infty, exp (-2 M)]` and `0` on `[exp (-M), +infty)`. Pairing it with
a smooth compactly supported radial bump `g` on `R^{n-1}` with `g(0) = 1` gives
`u_k(x', t) = g(x') * logCutoff (k + 1) t in C_c^infty(closure Omega)` satisfying
`h12NormSq n (u_k - 0) = O(1 / (k + 1)) -> 0` as `k -> infty`, while `u_k(x', 0) = g(x')`
is fixed and nonzero in `L^2(R^{n-1})` and, for a test function `phi(x', t) = g(x') * eta(t)`
with `eta = 1` on `[0, 1]`, the classical Green pairing satisfies
`integral_Omega (d_{x_n} u_k, u_k) * phi = -(1 / 2) * integral_{R^{n-1}} g(x')^3 dx' < 0`
for every `k`, whereas its value at `0` is `0`.
-/

noncomputable section

namespace Mo156542

open MeasureTheory Filter Set
open OMA.S_mo_156542
open scoped ContDiff ENNReal Topology BigOperators

/-! ## Global Lipschitz bound for `Real.smoothTransition` -/

lemma smoothTransition_deriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) :=
    hcd.continuous_deriv (by simp)
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 2) hcont.continuousOn with ⟨K, hK⟩
  refine ⟨max K 0 + 1, by positivity, fun x => ?_⟩
  have hB0 : 0 ≤ max K 0 + 1 := by positivity
  by_cases hlo : x < -1
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv, abs_zero]
    exact hB0
  · by_cases hhi : 2 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < x by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev).deriv, abs_zero]
      exact hB0
    · have hx : x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have h1 : |deriv Real.smoothTransition x| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK x hx
      exact h1.trans ((le_max_left K 0).trans (by linarith))

lemma smoothTransition_lipschitz {B : ℝ}
    (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B) (x y : ℝ) :
    |Real.smoothTransition x - Real.smoothTransition y| ≤ B * |x - y| := by
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hdiff z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hB z)
      (mem_univ y) (mem_univ x)

/-! ## Smooth logarithmic boundary cutoff `logCutoff M` -/

def logCutoff (M t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else Real.smoothTransition ((-Real.log t - M) / M)

lemma logCutoff_zero (M : ℝ) : logCutoff M 0 = 1 := by
  simp [logCutoff]

lemma logCutoff_nonneg (M t : ℝ) : 0 ≤ logCutoff M t := by
  unfold logCutoff
  split_ifs
  · exact zero_le_one
  · exact Real.smoothTransition.nonneg _

lemma logCutoff_le_one (M t : ℝ) : logCutoff M t ≤ 1 := by
  unfold logCutoff
  split_ifs
  · exact le_rfl
  · exact Real.smoothTransition.le_one _

lemma logCutoff_eq_one {M t : ℝ} (hM : 0 < M) (ht : t ≤ Real.exp (-2 * M)) :
    logCutoff M t = 1 := by
  unfold logCutoff
  split_ifs with h0
  · rfl
  · push Not at h0
    apply Real.smoothTransition.one_of_one_le
    have hlog : Real.log t ≤ -2 * M := by
      rw [← Real.log_exp (-2 * M)]
      exact Real.log_le_log h0 ht
    rw [one_le_div hM]
    linarith

lemma logCutoff_eq_zero {M t : ℝ} (hM : 0 < M) (ht : Real.exp (-M) ≤ t) :
    logCutoff M t = 0 := by
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos (-M)) ht
  rw [logCutoff, if_neg (not_le.mpr htpos)]
  apply Real.smoothTransition.zero_of_nonpos
  have hlog : -M ≤ Real.log t := by
    rw [← Real.log_exp (-M)]
    exact Real.log_le_log (Real.exp_pos (-M)) ht
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le

lemma logCutoff_contDiff {M : ℝ} (hM : 0 < M) : ContDiff ℝ (⊤ : ℕ∞) (logCutoff M) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  by_cases hlt : t₀ < Real.exp (-2 * M)
  · have hev : logCutoff M =ᶠ[𝓝 t₀] fun _ : ℝ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact logCutoff_eq_one hM ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht₀ : 0 < t₀ := lt_of_lt_of_le (Real.exp_pos (-2 * M)) (not_lt.mp hlt)
    have harg : ContDiffAt ℝ ∞ (fun t : ℝ => (-Real.log t - M) / M) t₀ :=
      (((Real.contDiffAt_log.mpr ht₀.ne').neg.sub contDiffAt_const).div_const M)
    have hcomp : ContDiffAt ℝ ∞
        (fun t : ℝ => Real.smoothTransition ((-Real.log t - M) / M)) t₀ :=
      Real.smoothTransition.contDiff.contDiffAt.comp t₀ harg
    have hev : logCutoff M =ᶠ[𝓝 t₀]
        fun t : ℝ => Real.smoothTransition ((-Real.log t - M) / M) := by
      filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
      rw [logCutoff, if_neg (not_le.mpr ht)]
    exact hcomp.congr_of_eventuallyEq hev

lemma logCutoff_sub_le {B M s t : ℝ} (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B)
    (hM : 0 < M) (hs : 0 < s) (hst : s ≤ t) :
    |logCutoff M t - logCutoff M s| ≤ B / M * (Real.log t - Real.log s) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [logCutoff, if_neg (not_le.mpr ht), logCutoff, if_neg (not_le.mpr hs)]
  have hlip := smoothTransition_lipschitz hB ((-Real.log t - M) / M) ((-Real.log s - M) / M)
  have hdiff : (-Real.log t - M) / M - (-Real.log s - M) / M =
      -((Real.log t - Real.log s) / M) := by ring
  have hnonneg : 0 ≤ (Real.log t - Real.log s) / M :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log hs hst)) hM.le
  rw [hdiff, abs_neg, abs_of_nonneg hnonneg] at hlip
  exact hlip.trans_eq (by ring)

/-! ## Elementary logarithmic and `lintegral` estimates -/

lemma log_le_four_rpow_quarter {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hrp : 0 < u ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hup _
  have h1 : Real.log (u ^ ((1 : ℝ) / 4)) ≤ u ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hrp
  rw [Real.log_rpow hup] at h1
  linarith

lemma log_sub_le_div {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.log t - Real.log s ≤ (t - s) / s := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [← Real.log_div ht.ne' hs.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht hs)
  have h2 : t / s - 1 = (t - s) / s := by field_simp [hs.ne']
  linarith

lemma lintegral_rpow_neg_half_Ioc {a : ℝ} (ha : 0 < a) :
    (∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2))) =
      ENNReal.ofReal (2 * a ^ ((1 : ℝ) / 2)) := by
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-(1 : ℝ) / 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)] fun s : ℝ => s ^ (-(1 : ℝ) / 2) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => Real.rpow_nonneg hs.1.le _
  have heq : ENNReal.ofReal (∫ s in Ioc (0 : ℝ) a, s ^ (-(1 : ℝ) / 2)) =
      ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) :=
    ofReal_integral_eq_lintegral_ofReal hint.1 hnn
  rw [← heq, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num), sub_zero]
  congr 1
  ring

lemma lintegral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal t⁻¹) = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
    fun t ht => continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne' |>.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ => t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => inv_nonneg.mpr (lt_trans ha ht.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab]
  have hftc : (∫ t in a..b, t⁻¹) = Real.log b - Real.log a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        exact Real.hasDerivAt_log (lt_of_lt_of_le ha ht.1).ne')
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)
  rw [hftc]

lemma lintegral_inv_sq_Ioi_le {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioi a, ENNReal.ofReal ((t ^ 2)⁻¹)) ≤ ENNReal.ofReal a⁻¹ := by
  have hunion : Ioi a = ⋃ k : ℕ, Ioc a (a + (k : ℝ) + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun ht => ?_, fun ⟨_, h1, _⟩ => h1⟩
    rcases exists_nat_ge (t - a) with ⟨k, hk⟩
    exact ⟨k, ht, by linarith⟩
  have hmono : Monotone (fun k : ℕ => Ioc a (a + (k : ℝ) + 1)) := fun i j hij t ht =>
    ⟨ht.1, ht.2.trans (by have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij; linarith)⟩
  have hmeas_fn : ∀ k : ℕ, MeasurableSet (Ioc a (a + (k : ℝ) + 1)) := fun _ => measurableSet_Ioc
  have hli : (∫⁻ t in ⋃ k : ℕ, Ioc a (a + (k : ℝ) + 1), ENNReal.ofReal ((t ^ 2)⁻¹)) =
      ⨆ k : ℕ, ∫⁻ t in Ioc a (a + (k : ℝ) + 1), ENNReal.ofReal ((t ^ 2)⁻¹) := by
    simp_rw [← lintegral_indicator (hmeas_fn _), ← lintegral_indicator (MeasurableSet.iUnion hmeas_fn)]
    have hind : Set.indicator (⋃ k : ℕ, Ioc a (a + (k : ℝ) + 1))
        (fun t : ℝ => ENNReal.ofReal ((t ^ 2)⁻¹)) =
        fun t => ⨆ k : ℕ, Set.indicator (Ioc a (a + (k : ℝ) + 1))
          (fun s : ℝ => ENNReal.ofReal ((s ^ 2)⁻¹)) t := by
      ext t
      by_cases ht : t ∈ ⋃ k : ℕ, Ioc a (a + (k : ℝ) + 1)
      · rw [indicator_of_mem ht]
        rcases mem_iUnion.mp ht with ⟨k₀, hk₀⟩
        refine le_antisymm ?_ (iSup_le fun k => indicator_le_self _ _ t)
        exact le_trans (by rw [indicator_of_mem hk₀])
          (le_iSup (fun k : ℕ => Set.indicator (Ioc a (a + (k : ℝ) + 1))
            (fun s : ℝ => ENNReal.ofReal ((s ^ 2)⁻¹)) t) k₀)
      · simp only [indicator_of_notMem ht]
        have hall : ∀ k : ℕ, t ∉ Ioc a (a + (k : ℝ) + 1) := fun k hk => ht (mem_iUnion.mpr ⟨k, hk⟩)
        simp [hall]
    have hmon_f : Monotone (fun (k : ℕ) (t : ℝ) => Set.indicator (Ioc a (a + (k : ℝ) + 1))
        (fun s : ℝ => ENNReal.ofReal ((s ^ 2)⁻¹)) t) :=
      fun i j hij t => indicator_le_indicator_of_subset (hmono hij) (fun _ => bot_le) t
    rw [hind]
    exact lintegral_iSup (fun k => ((measurable_id'.pow_const 2).inv.ennreal_ofReal).indicator
      (hmeas_fn k)) hmon_f
  rw [hunion, hli]
  refine iSup_le fun k => ?_
  let b : ℝ := a + (k : ℝ) + 1
  have hab : a ≤ b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc a b) := fun t ht =>
    ((continuous_pow 2).continuousAt.inv₀
      (pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun t : ℝ => (t ^ 2)⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t _ => inv_nonneg.mpr (sq_nonneg t)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hab]
  have hftc : (∫ t in a..b, (t ^ 2)⁻¹) = -b⁻¹ - (-a⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        simpa only [neg_neg] using (hasDerivAt_inv (lt_of_lt_of_le ha ht.1).ne').neg)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)
  rw [hftc]
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  exact ENNReal.ofReal_le_ofReal (by have := inv_nonneg.mpr hbpos.le; linarith)

/-! ## `H^{1/2}(0, +infty)` decay of `logCutoff M` -/

lemma logCutoff_inner_mid_le {B M t : ℝ} (hB0 : 0 < B)
    (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B) (hM : 0 < M) (ht : 0 < t) :
    (∫⁻ s in Ioo (0 : ℝ) t,
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) ≤
      ENNReal.ofReal (130 * B ^ 2 / M ^ 2 * t⁻¹) := by
  have hsplit : Ioo (0 : ℝ) t = Ioc (0 : ℝ) (t / 2) ∪ Ioo (t / 2) t := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt s (t / 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hI1 : (∫⁻ s in Ioc (0 : ℝ) (t / 2),
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) ≤
      ENNReal.ofReal (128 * B ^ 2 / M ^ 2 * t⁻¹) := by
    let c : ℝ := 64 * B ^ 2 / (M ^ 2 * t ^ ((3 : ℝ) / 2))
    have hpt : ∀ s ∈ Ioc (0 : ℝ) (t / 2),
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2) ≤
          ENNReal.ofReal c * ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) := by
      intro s ⟨hs0, hst2⟩
      have hts : t / 2 ≤ t - s := by linarith
      have hlip := logCutoff_sub_le hB hM hs0 (show s ≤ t by linarith)
      rw [← Real.log_div ht.ne' hs0.ne'] at hlip
      have hlog := log_le_four_rpow_quarter (show 1 ≤ t / s by rw [one_le_div hs0]; linarith)
      have hnum_abs : |logCutoff M t - logCutoff M s| ≤
          4 * B / M * (t / s) ^ ((1 : ℝ) / 4) := by
        have h1 : B / M * Real.log (t / s) ≤ B / M * (4 * (t / s) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hlog (div_nonneg hB0.le hM.le)
        exact hlip.trans (h1.trans_eq (by ring))
      have hsq : (logCutoff M t - logCutoff M s) ^ 2 ≤
          16 * B ^ 2 / M ^ 2 * (t / s) ^ ((1 : ℝ) / 2) := by
        have h2 : |logCutoff M t - logCutoff M s| ^ 2 ≤
            (4 * B / M * (t / s) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnum_abs 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast ((t / s) ^ _),
          ← Real.rpow_mul (div_nonneg ht.le hs0.le),
          show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num] at h2
        exact h2.trans_eq (by ring)
      have hden : (t / 2) ^ 2 ≤ (t - s) ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
      have hquot : (logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2 ≤
          c * s ^ (-(1 : ℝ) / 2) := by
        calc (logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2
            ≤ (16 * B ^ 2 / M ^ 2 * (t / s) ^ ((1 : ℝ) / 2)) / (t / 2) ^ 2 :=
              div_le_div₀ (by positivity) hsq (by positivity) hden
          _ = 64 * B ^ 2 / M ^ 2 * (t ^ ((1 : ℝ) / 2) / t ^ 2) * (s ^ ((1 : ℝ) / 2))⁻¹ := by
              rw [Real.div_rpow ht.le hs0.le]; field_simp [ht.ne', hM.ne']; ring
          _ = c * s ^ (-(1 : ℝ) / 2) := by
              have ht_pow : t ^ ((1 : ℝ) / 2) / t ^ 2 = (t ^ ((3 : ℝ) / 2))⁻¹ := by
                rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht, ← Real.rpow_neg ht.le]
                norm_num
              have hs_pow : (s ^ ((1 : ℝ) / 2))⁻¹ = s ^ (-(1 : ℝ) / 2) := by
                rw [← Real.rpow_neg hs0.le]; norm_num
              rw [ht_pow, hs_pow]; dsimp only [c]; ring
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
      exact ENNReal.ofReal_le_ofReal hquot
    calc (∫⁻ s in Ioc (0 : ℝ) (t / 2),
            ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2))
        ≤ ∫⁻ s in Ioc (0 : ℝ) (t / 2),
            ENNReal.ofReal c * ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal c * ENNReal.ofReal (2 * (t / 2) ^ ((1 : ℝ) / 2)) := by
          rw [lintegral_const_mul _ (measurable_id'.pow_const _).ennreal_ofReal,
            lintegral_rpow_neg_half_Ioc (half_pos ht)]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * t ^ ((1 : ℝ) / 2)) := by
          gcongr; linarith
      _ = ENNReal.ofReal (128 * B ^ 2 / M ^ 2 * t⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
          congr 1
          dsimp only [c]
          have htp : t ^ ((1 : ℝ) / 2) / t ^ ((3 : ℝ) / 2) = t⁻¹ := by
            rw [← Real.rpow_sub ht, show (1 : ℝ) / 2 - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
          calc 64 * B ^ 2 / (M ^ 2 * t ^ ((3 : ℝ) / 2)) * (2 * t ^ ((1 : ℝ) / 2))
              = 128 * B ^ 2 / M ^ 2 * (t ^ ((1 : ℝ) / 2) / t ^ ((3 : ℝ) / 2)) := by ring
            _ = 128 * B ^ 2 / M ^ 2 * t⁻¹ := by rw [htp]
  have hI2 : (∫⁻ s in Ioo (t / 2) t,
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) ≤
      ENNReal.ofReal (2 * B ^ 2 / M ^ 2 * t⁻¹) := by
    have hpt : ∀ s ∈ Ioo (t / 2) t,
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2) ≤
          ENNReal.ofReal (4 * B ^ 2 / (M ^ 2 * t ^ 2)) := by
      intro s ⟨hst2, hst⟩
      have hs0 : 0 < s := by linarith
      have hts : 0 < t - s := sub_pos.mpr hst
      have h1 : |logCutoff M t - logCutoff M s| ≤ 2 * B / (M * t) * (t - s) := by
        calc |logCutoff M t - logCutoff M s|
            ≤ B / M * (Real.log t - Real.log s) := logCutoff_sub_le hB hM hs0 hst.le
          _ ≤ B / M * ((t - s) / s) :=
              mul_le_mul_of_nonneg_left (log_sub_le_div hs0 hst.le) (div_nonneg hB0.le hM.le)
          _ ≤ B / M * ((t - s) / (t / 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hts.le (half_pos ht) hst2.le)
                (div_nonneg hB0.le hM.le)
          _ = 2 * B / (M * t) * (t - s) := by field_simp [hM.ne', ht.ne']
      have hsq : (logCutoff M t - logCutoff M s) ^ 2 ≤
          4 * B ^ 2 / (M ^ 2 * t ^ 2) * (t - s) ^ 2 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        exact h2.trans_eq (by ring)
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos hts)).mpr hsq)
    calc (∫⁻ s in Ioo (t / 2) t,
            ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2))
        ≤ ∫⁻ _ in Ioo (t / 2) t, ENNReal.ofReal (4 * B ^ 2 / (M ^ 2 * t ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ENNReal.ofReal (4 * B ^ 2 / (M ^ 2 * t ^ 2)) * ENNReal.ofReal (t - t / 2) := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ = ENNReal.ofReal (2 * B ^ 2 / M ^ 2 * t⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hM.ne', ht.ne']; ring
  rw [hsplit]
  calc (∫⁻ s in Ioc (0 : ℝ) (t / 2) ∪ Ioo (t / 2) t,
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2))
      ≤ (∫⁻ s in Ioc (0 : ℝ) (t / 2),
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) +
        (∫⁻ s in Ioo (t / 2) t,
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (128 * B ^ 2 / M ^ 2 * t⁻¹) +
        ENNReal.ofReal (2 * B ^ 2 / M ^ 2 * t⁻¹) := add_le_add hI1 hI2
    _ = ENNReal.ofReal (130 * B ^ 2 / M ^ 2 * t⁻¹) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma logCutoff_inner_tail_le {B M t : ℝ} (hB0 : 0 < B)
    (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B) (hM : 0 < M)
    (ht : 2 * Real.exp (-M) < t) :
    (∫⁻ s in Ioo (0 : ℝ) t,
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) ≤
      ENNReal.ofReal (128 * B ^ 2 * Real.exp (-M) / M ^ 2 * (t ^ 2)⁻¹) := by
  let b : ℝ := Real.exp (-M)
  have hb : 0 < b := Real.exp_pos (-M)
  have hbt : b < t := by linarith
  have ht0 : 0 < t := lt_trans hb hbt
  have hct : logCutoff M t = 0 := logCutoff_eq_zero hM hbt.le
  have hcb : logCutoff M b = 0 := logCutoff_eq_zero hM le_rfl
  have hsplit : Ioo (0 : ℝ) t = Ioc (0 : ℝ) b ∪ Ioo b t := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt s b with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hzero : (∫⁻ s in Ioo b t,
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) = 0 := by
    have h0 : ∀ s ∈ Ioo b t,
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2) = 0 := fun s hs => by
      rw [hct, logCutoff_eq_zero hM hs.1.le, sub_self, zero_pow two_ne_zero, zero_div,
        ENNReal.ofReal_zero]
    simp [setLIntegral_congr_fun measurableSet_Ioo h0]
  let c : ℝ := 64 * B ^ 2 * b ^ ((1 : ℝ) / 2) / (M ^ 2 * t ^ 2)
  have hpt : ∀ s ∈ Ioc (0 : ℝ) b,
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2) ≤
        ENNReal.ofReal c * ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) := by
    intro s ⟨hs0, hsb⟩
    have hts : t / 2 ≤ t - s := by linarith
    have hlip : |logCutoff M s| ≤ B / M * Real.log (b / s) := by
      have h := logCutoff_sub_le hB hM hs0 hsb
      rw [hcb, zero_sub, abs_neg, ← Real.log_div hb.ne' hs0.ne'] at h
      exact h
    have hlog := log_le_four_rpow_quarter (show 1 ≤ b / s by rw [one_le_div hs0]; exact hsb)
    have habs : |logCutoff M t - logCutoff M s| ≤ 4 * B / M * (b / s) ^ ((1 : ℝ) / 4) := by
      rw [hct, zero_sub, abs_neg]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hlog (div_nonneg hB0.le hM.le)).trans_eq
        (by ring))
    have hsq : (logCutoff M t - logCutoff M s) ^ 2 ≤
        16 * B ^ 2 / M ^ 2 * (b / s) ^ ((1 : ℝ) / 2) := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((b / s) ^ _),
        ← Real.rpow_mul (div_nonneg hb.le hs0.le),
        show (1 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num] at h2
      exact h2.trans_eq (by ring)
    have hden : (t / 2) ^ 2 ≤ (t - s) ^ 2 := pow_le_pow_left₀ (by positivity) hts 2
    have hquot : (logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2 ≤
        c * s ^ (-(1 : ℝ) / 2) := by
      calc (logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2
          ≤ (16 * B ^ 2 / M ^ 2 * (b / s) ^ ((1 : ℝ) / 2)) / (t / 2) ^ 2 :=
            div_le_div₀ (by positivity) hsq (by positivity) hden
        _ = c * s ^ (-(1 : ℝ) / 2) := by
            have hs_pow : (s ^ ((1 : ℝ) / 2))⁻¹ = s ^ (-(1 : ℝ) / 2) := by
              rw [← Real.rpow_neg hs0.le]; norm_num
            rw [Real.div_rpow hb.le hs0.le, show b ^ ((1 : ℝ) / 2) / s ^ ((1 : ℝ) / 2) =
              b ^ ((1 : ℝ) / 2) * (s ^ ((1 : ℝ) / 2))⁻¹ from div_eq_mul_inv _ _, hs_pow]
            dsimp only [c]; field_simp [hM.ne', ht0.ne']; ring
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
    exact ENNReal.ofReal_le_ofReal hquot
  have h1 : (∫⁻ s in Ioo (0 : ℝ) t,
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)) ≤
      ∫⁻ s in Ioc (0 : ℝ) b,
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2) := by
    rw [hsplit]
    exact (lintegral_union_le _ _ _).trans (by rw [hzero, add_zero])
  refine h1.trans ?_
  calc (∫⁻ s in Ioc (0 : ℝ) b,
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2))
      ≤ ∫⁻ s in Ioc (0 : ℝ) b, ENNReal.ofReal c * ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal c * ENNReal.ofReal (2 * b ^ ((1 : ℝ) / 2)) := by
        rw [lintegral_const_mul _ (measurable_id'.pow_const _).ennreal_ofReal,
          lintegral_rpow_neg_half_Ioc hb]
    _ = ENNReal.ofReal (128 * B ^ 2 * b / M ^ 2 * (t ^ 2)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c)]
        congr 1; dsimp only [c]
        have hbb : b ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) = b := by
          rw [← Real.rpow_add hb]; norm_num
        calc 64 * B ^ 2 * b ^ ((1 : ℝ) / 2) / (M ^ 2 * t ^ 2) * (2 * b ^ ((1 : ℝ) / 2))
            = 128 * B ^ 2 * (b ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) / M ^ 2 * (t ^ 2)⁻¹ := by
              ring
          _ = 128 * B ^ 2 * b / M ^ 2 * (t ^ 2)⁻¹ := by rw [hbb]

lemma logCutoff_gagliardo_le {B M : ℝ} (hB0 : 0 < B)
    (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B) (hM : 1 ≤ M) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) / ENNReal.ofReal ((t - s) ^ 2)) ≤
      ENNReal.ofReal (648 * B ^ 2 / M) := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let K : ℝ → ℝ → ℝ≥0∞ := fun t s =>
    ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2 / (t - s) ^ 2)
  have hK_eq : ∀ t s : ℝ,
      ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) / ENNReal.ofReal ((t - s) ^ 2) =
        K t s := fun t s => by
    by_cases h : t = s
    · simp [K, h]
    · have hpos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      exact (ENNReal.ofReal_div_of_pos hpos).symm
  simp_rw [hK_eq]
  have hfc : Continuous (logCutoff M) := (logCutoff_contDiff hMp).continuous
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
    · exact ((hfc.comp continuous_fst).sub (hfc.comp continuous_snd) |>.pow 2).measurable
    · exact ((continuous_fst.sub continuous_snd).pow 2).measurable
  have hK_symm : ∀ t s : ℝ, K s t = K t s := fun t s => by
    dsimp only [K]; congr 1; ring
  let a : ℝ := Real.exp (-2 * M)
  let d : ℝ := 2 * Real.exp (-M)
  have ha : 0 < a := Real.exp_pos _
  have had : a < d := by
    have h1 : Real.exp (-2 * M) < Real.exp (-M) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : 0 < Real.exp (-M) := Real.exp_pos _
    dsimp only [a, d]; linarith
  have hhalf : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) t, K t s) ≤
      ENNReal.ofReal (324 * B ^ 2 / M) := by
    have hpart : Ioi (0 : ℝ) = Ioc (0 : ℝ) a ∪ Ioc a d ∪ Ioi d := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t a with h1 | h1
        · exact Or.inl (Or.inl ⟨ht, h1⟩)
        · rcases le_or_gt t d with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | h1) <;> linarith
    have hA : (∫⁻ t in Ioc (0 : ℝ) a, ∫⁻ s in Ioo (0 : ℝ) t, K t s) = 0 := by
      have hA0 : ∀ t ∈ Ioc (0 : ℝ) a, (∫⁻ s in Ioo (0 : ℝ) t, K t s) = 0 := fun t ht => by
        have h0 : ∀ s ∈ Ioo (0 : ℝ) t, K t s = 0 := fun s hs => by
          dsimp only [K]
          rw [logCutoff_eq_one hMp ht.2, logCutoff_eq_one hMp (hs.2.le.trans ht.2),
            sub_self, zero_pow two_ne_zero, zero_div, ENNReal.ofReal_zero]
        simp [setLIntegral_congr_fun measurableSet_Ioo h0]
      simp [setLIntegral_congr_fun measurableSet_Ioc hA0]
    have hMid : (∫⁻ t in Ioc a d, ∫⁻ s in Ioo (0 : ℝ) t, K t s) ≤
        ENNReal.ofReal (260 * B ^ 2 / M) := by
      calc (∫⁻ t in Ioc a d, ∫⁻ s in Ioo (0 : ℝ) t, K t s)
          ≤ ∫⁻ t in Ioc a d, ENNReal.ofReal (130 * B ^ 2 / M ^ 2) * ENNReal.ofReal t⁻¹ := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact logCutoff_inner_mid_le hB0 hB hMp (lt_trans ha ht.1)
        _ = ENNReal.ofReal (130 * B ^ 2 / M ^ 2) * ENNReal.ofReal (Real.log d - Real.log a) := by
            rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal, lintegral_inv_Ioc ha had.le]
        _ ≤ ENNReal.ofReal (260 * B ^ 2 / M) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hld : Real.log d - Real.log a = Real.log 2 + M := by
              dsimp only [a, d]
              rw [Real.log_mul two_ne_zero (Real.exp_pos (-M)).ne', Real.log_exp, Real.log_exp]
              ring
            have hlog2 : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
            rw [hld]
            have hle : Real.log 2 + M ≤ 2 * M := by linarith
            calc 130 * B ^ 2 / M ^ 2 * (Real.log 2 + M)
                ≤ 130 * B ^ 2 / M ^ 2 * (2 * M) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = 260 * B ^ 2 / M := by field_simp [hMp.ne']; ring
    have hTail : (∫⁻ t in Ioi d, ∫⁻ s in Ioo (0 : ℝ) t, K t s) ≤
        ENNReal.ofReal (64 * B ^ 2 / M) := by
      let cT : ℝ := 128 * B ^ 2 * Real.exp (-M) / M ^ 2
      calc (∫⁻ t in Ioi d, ∫⁻ s in Ioo (0 : ℝ) t, K t s)
          ≤ ∫⁻ t in Ioi d, ENNReal.ofReal cT * ENNReal.ofReal ((t ^ 2)⁻¹) := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ cT)]
            exact logCutoff_inner_tail_le hB0 hB hMp ht
        _ = ENNReal.ofReal cT * ∫⁻ t in Ioi d, ENNReal.ofReal ((t ^ 2)⁻¹) :=
            lintegral_const_mul _ ((measurable_id'.pow_const 2).inv.ennreal_ofReal)
        _ ≤ ENNReal.ofReal cT * ENNReal.ofReal d⁻¹ :=
            mul_le_mul_right (lintegral_inv_sq_Ioi_le (lt_trans ha had)) _
        _ = ENNReal.ofReal (64 * B ^ 2 / M ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ cT)]
            congr 1; dsimp only [cT, d]
            have he : Real.exp (-M) ≠ 0 := (Real.exp_pos (-M)).ne'
            field_simp [hMp.ne', he]; ring
        _ ≤ ENNReal.ofReal (64 * B ^ 2 / M) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact div_le_div_of_nonneg_left (by positivity) hMp
              (by nlinarith : M ≤ M ^ 2)
    rw [hpart]
    calc (∫⁻ t in Ioc (0 : ℝ) a ∪ Ioc a d ∪ Ioi d, ∫⁻ s in Ioo (0 : ℝ) t, K t s)
        ≤ (∫⁻ t in Ioc (0 : ℝ) a, ∫⁻ s in Ioo (0 : ℝ) t, K t s) +
          (∫⁻ t in Ioc a d, ∫⁻ s in Ioo (0 : ℝ) t, K t s) +
          (∫⁻ t in Ioi d, ∫⁻ s in Ioo (0 : ℝ) t, K t s) :=
          (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
      _ ≤ 0 + ENNReal.ofReal (260 * B ^ 2 / M) + ENNReal.ofReal (64 * B ^ 2 / M) := by
          rw [hA]; exact add_le_add (add_le_add_right hMid 0) hTail
      _ = ENNReal.ofReal (324 * B ^ 2 / M) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hupper : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi t, K t s) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) t, K t s := by
    let μpos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hL' : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi t, K t s) =
        ∫⁻ t, (∫⁻ s, Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry K) (t, s) ∂μpos)
          ∂μpos := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have heq : (fun s => Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (Function.uncurry K) (t, s)) = Set.indicator (Ioi t) (K t) := by
        ext s; by_cases h : t < s <;> simp [h]
      have hint_eq : Ioi t ∩ Ioi (0 : ℝ) = Ioi t :=
        inter_eq_left.mpr fun s (hs : t < s) => lt_trans ht hs
      rw [heq, lintegral_indicator measurableSet_Ioi]
      dsimp only [μpos]
      rw [Measure.restrict_restrict measurableSet_Ioi, hint_eq]
    have hR' : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) s, K s t) =
        ∫⁻ s, (∫⁻ t, Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry K) (t, s) ∂μpos)
          ∂μpos := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (_ : 0 < s) => ?_
      have heq : (fun t => Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (Function.uncurry K) (t, s)) = Set.indicator (Iio s) (K s) := by
        ext t; by_cases h : t < s <;> simp [h, hK_symm s t]
      have hint_eq : Iio s ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) s := by
        ext t; simp [and_comm]
      rw [heq, lintegral_indicator measurableSet_Iio]
      dsimp only [μpos]
      rw [Measure.restrict_restrict measurableSet_Iio, hint_eq]
    have hswap := lintegral_lintegral_swap (μ := μpos) (ν := μpos)
      (f := fun t s => Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry K) (t, s))
      (hK_meas.indicator (measurableSet_lt measurable_fst measurable_snd)).aemeasurable
    rw [hL', hR', hswap]
  calc (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K t s)
      ≤ (∫⁻ t in Ioi (0 : ℝ),
          ((∫⁻ s in Ioo (0 : ℝ) t, K t s) + (∫⁻ s in Ioi t, K t s))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hdecomp : Ioi (0 : ℝ) = (Ioo (0 : ℝ) t ∪ Ioi t) ∪ {t} := by
          ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
          constructor
          · intro hs
            rcases lt_trichotomy s t with h | h | h
            · exact Or.inl (Or.inl ⟨hs, h⟩)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro ((⟨h, _⟩ | h) | rfl) <;> linarith
        have hsing : (∫⁻ s in ({t} : Set ℝ), K t s) = 0 := by simp
        rw [hdecomp]
        exact (lintegral_union_le _ _ _).trans
          (by rw [hsing, add_zero]; exact lintegral_union_le _ _ _)
    _ = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) t, K t s) +
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi t, K t s) := by
        refine lintegral_add_left' ?_ _
        have h1 : Measurable (fun t : ℝ =>
            ∫⁻ s : ℝ, Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
              (Function.uncurry K) (t, s) ∂volume) :=
          Measurable.lintegral_prod_right'
            (hK_meas.indicator ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_lt measurable_snd measurable_fst)))
        refine h1.aemeasurable.congr (Eventually.of_forall fun t => ?_)
        dsimp only
        have heq : (fun s => Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
            (Function.uncurry K) (t, s)) = Set.indicator (Ioo 0 t) (K t) := by
          ext s; by_cases h : 0 < s ∧ s < t <;> simp [h]
        rw [heq, lintegral_indicator measurableSet_Ioo]
    _ ≤ ENNReal.ofReal (324 * B ^ 2 / M) + ENNReal.ofReal (324 * B ^ 2 / M) := by
        rw [hupper]; exact add_le_add hhalf hhalf
    _ = ENNReal.ofReal (648 * B ^ 2 / M) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma logCutoff_l2_le {M : ℝ} (hM : 1 ≤ M) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((logCutoff M t) ^ 2)) ≤ ENNReal.ofReal (1 / M) := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let b : ℝ := Real.exp (-M)
  have hpart : Ioi (0 : ℝ) = Ioc (0 : ℝ) b ∪ Ioi b := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun ht => (le_or_gt t b).imp (fun h => ⟨ht, h⟩) id,
      fun h => h.elim And.left (lt_trans (Real.exp_pos (-M)))⟩
  have hzero : (∫⁻ t in Ioi b, ENNReal.ofReal ((logCutoff M t) ^ 2)) = 0 := by
    have h0 : ∀ t ∈ Ioi b, ENNReal.ofReal ((logCutoff M t) ^ 2) = 0 := fun t (ht : b < t) => by
      rw [logCutoff_eq_zero hMp ht.le, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    simp [setLIntegral_congr_fun measurableSet_Ioi h0]
  have hle1 : (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal ((logCutoff M t) ^ 2)) ≤
      ENNReal.ofReal b := by
    calc (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal ((logCutoff M t) ^ 2))
        ≤ ∫⁻ _ in Ioc (0 : ℝ) b, ENNReal.ofReal 1 := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ => ENNReal.ofReal_le_ofReal ?_
          nlinarith [logCutoff_nonneg M t, logCutoff_le_one M t]
      _ = ENNReal.ofReal b := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
  have hb_le : b ≤ 1 / M := by
    dsimp only [b]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hMp ((by linarith : M ≤ M + 1).trans (Real.add_one_le_exp M))
  rw [hpart]
  exact (lintegral_union_le _ _ _).trans
    (by rw [hzero, add_zero]; exact hle1.trans (ENNReal.ofReal_le_ofReal hb_le))

/-! ## Smooth compactly supported radial bump on `R^{n-1}` -/

def bdryBump (n : ℕ) (x' : Bdry n) : ℝ :=
  Real.smoothTransition (2 - ∑ i : Fin (n - 1), (x' i) ^ 2)

lemma bdryBump_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bdryBump n) := by
  refine Real.smoothTransition.contDiff.comp (contDiff_const.sub ?_)
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

lemma bdryBump_zero (n : ℕ) : bdryBump n 0 = 1 := by
  simp only [bdryBump, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, sub_zero]
  exact Real.smoothTransition.one_of_one_le one_le_two

lemma bdryBump_nonneg (n : ℕ) (x' : Bdry n) : 0 ≤ bdryBump n x' :=
  Real.smoothTransition.nonneg _

lemma bdryBump_le_one (n : ℕ) (x' : Bdry n) : bdryBump n x' ≤ 1 :=
  Real.smoothTransition.le_one _

lemma bdryBump_eq_zero_of_norm (n : ℕ) {x' : Bdry n} (hx : 2 ≤ ‖x'‖) :
    bdryBump n x' = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hex : ∃ i : Fin (n - 1), 2 ≤ |x' i| := by
    by_contra hall
    push Not at hall
    have hlt : ‖x'‖ < 2 := (pi_norm_lt_iff two_pos).mpr fun i => by
      simpa only [Real.norm_eq_abs] using hall i
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hi₀_sq : (4 : ℝ) ≤ (x' i₀) ^ 2 := by
    have := pow_le_pow_left₀ two_pos.le hi₀ 2
    rw [sq_abs] at this; linarith
  have hle : (x' i₀) ^ 2 ≤ ∑ i : Fin (n - 1), (x' i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (x' i)) (Finset.mem_univ i₀)
  linarith

lemma bdryBump_l2_lt_top (n : ℕ) :
    (∫⁻ x' : Bdry n, ENNReal.ofReal ((bdryBump n x') ^ 2)) < ⊤ := by
  have hle : ∀ x' : Bdry n, ENNReal.ofReal ((bdryBump n x') ^ 2) ≤
      Set.indicator (Metric.closedBall (0 : Bdry n) 2) (fun _ => (1 : ℝ≥0∞)) x' := by
    intro x'
    by_cases hx : x' ∈ Metric.closedBall (0 : Bdry n) 2
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [bdryBump_nonneg n x', bdryBump_le_one n x'])
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [bdryBump_eq_zero_of_norm n hx.le, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact bot_le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, one_mul]
  exact isCompact_closedBall (0 : Bdry n) 2 |>.measure_lt_top

lemma bdryBump_not_ae_zero (n : ℕ) :
    ¬ ((fun x' : Bdry n => bdryBump n x') =ᵐ[volume] (0 : Bdry n → ℝ)) := by
  intro hae
  have hcont : Continuous (bdryBump n) := (bdryBump_contDiff n).continuous
  have hopen : IsOpen {x' : Bdry n | (0 : ℝ) < bdryBump n x'} :=
    isOpen_lt continuous_const hcont
  have hne : ({x' : Bdry n | (0 : ℝ) < bdryBump n x'}).Nonempty :=
    ⟨0, by simp [bdryBump_zero]⟩
  have hpos : 0 < volume {x' : Bdry n | (0 : ℝ) < bdryBump n x'} := hopen.measure_pos volume hne
  have hzero : volume {x' : Bdry n | (0 : ℝ) < bdryBump n x'} = 0 :=
    measure_mono_null (fun x' (hx' : 0 < bdryBump n x') => ne_of_gt hx') (ae_iff.mp hae)
  exact hpos.ne' hzero

/-! ## Product counterexample sequence `approxSeq n k` in `C_c^infty(closure Omega)` -/

def approxSeq (n : ℕ) (k : ℕ) (x : Bdry n × ℝ) : ℝ :=
  bdryBump n x.1 * logCutoff ((k : ℝ) + 1) x.2

lemma approxSeq_smoothCompact (n : ℕ) (k : ℕ) :
    IsSmoothCompactClosedHalfSpace n (approxSeq n k) := by
  have hMp : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨⟨approxSeq n k,
    ((bdryBump_contDiff n).comp contDiff_fst).mul
      ((logCutoff_contDiff hMp).comp contDiff_snd),
    fun _ _ => rfl⟩, ?_⟩
  let K : Set (Bdry n × ℝ) := Metric.closedBall (0 : Bdry n) 2 ×ˢ Icc (0 : ℝ) 1
  have hKc : IsCompact K := (isCompact_closedBall 0 2).prod isCompact_Icc
  refine hKc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKc.isClosed)
  rintro ⟨x', t⟩ ⟨(ht0 : 0 ≤ t), hne⟩
  refine ⟨?_, ht0, ?_⟩
  · by_contra hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hne (by simp [approxSeq, bdryBump_eq_zero_of_norm n hx.le])
  · by_contra ht1
    push Not at ht1
    have hexp : Real.exp (-((k : ℝ) + 1)) ≤ t :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans ht1.le
    exact hne (by simp [approxSeq, logCutoff_eq_zero hMp hexp])

lemma zero_smoothCompact (n : ℕ) :
    IsSmoothCompactClosedHalfSpace n (0 : Bdry n × ℝ → ℝ) := by
  refine ⟨⟨0, contDiff_const, fun _ _ => rfl⟩, ?_⟩
  have hempty : {x ∈ ClosedHalfSpace n | (0 : Bdry n × ℝ → ℝ) x ≠ 0} = ∅ := by
    ext x; simp
  rw [hempty, closure_empty]
  exact isCompact_empty

lemma approxSeq_normSq_le (n : ℕ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ B) (k : ℕ) :
    h12NormSq n (approxSeq n k) ≤
      (∫⁻ x' : Bdry n, ENNReal.ofReal ((bdryBump n x') ^ 2)) *
        ENNReal.ofReal ((1 + 648 * B ^ 2) / ((k : ℝ) + 1)) := by
  let M : ℝ := (k : ℝ) + 1
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let G : ℝ≥0∞ := ∫⁻ x' : Bdry n, ENNReal.ofReal ((bdryBump n x') ^ 2)
  have hgm : Measurable (fun x' : Bdry n => ENNReal.ofReal ((bdryBump n x') ^ 2)) :=
    ((bdryBump_contDiff n).continuous.pow 2).measurable.ennreal_ofReal
  have hfm : Measurable (fun t : ℝ => ENNReal.ofReal ((logCutoff M t) ^ 2)) :=
    ((logCutoff_contDiff hMp).continuous.pow 2).measurable.ennreal_ofReal
  have hl2 : (∫⁻ x in HalfSpace n, ENNReal.ofReal ((approxSeq n k x) ^ 2)) ≤
      G * ENNReal.ofReal (1 / M) := by
    have hprod : volume.restrict (HalfSpace n) =
        (volume : Measure (Bdry n)).prod (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure (Bdry n))), Measure.prod_restrict]
      congr 1; ext ⟨x', t⟩; simp [HalfSpace]
    have hpm : Measurable (fun x : Bdry n × ℝ => ENNReal.ofReal ((approxSeq n k x) ^ 2)) :=
      ((((bdryBump_contDiff n).continuous.comp continuous_fst).mul
        ((logCutoff_contDiff hMp).continuous.comp continuous_snd)).pow 2).measurable.ennreal_ofReal
    rw [hprod, lintegral_prod _ hpm.aemeasurable]
    have hfac : (∫⁻ x' : Bdry n, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((approxSeq n k (x', t)) ^ 2)) =
        G * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((logCutoff M t) ^ 2) := by
      have h1 : ∀ x' : Bdry n,
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((approxSeq n k (x', t)) ^ 2)) =
            ENNReal.ofReal ((bdryBump n x') ^ 2) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((logCutoff M t) ^ 2) := fun x' => by
        have h2 : (fun t : ℝ => ENNReal.ofReal ((approxSeq n k (x', t)) ^ 2)) =
            fun t : ℝ => ENNReal.ofReal ((bdryBump n x') ^ 2) *
              ENNReal.ofReal ((logCutoff M t) ^ 2) := by
          ext t; dsimp only [approxSeq]
          rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        rw [h2, lintegral_const_mul _ hfm]
      simp_rw [h1]
      exact lintegral_mul_const _ hgm
    rw [hfac]
    exact mul_le_mul_right (logCutoff_l2_le hM) G
  have hsemi : h12SeminormSq n (approxSeq n k) ≤ G * ENNReal.ofReal (648 * B ^ 2 / M) := by
    have hslice : ∀ t s : ℝ,
        (∫⁻ x' : Bdry n, ENNReal.ofReal ((approxSeq n k (x', t) - approxSeq n k (x', s)) ^ 2)) /
          ENNReal.ofReal ((t - s) ^ 2) =
        G * (ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) /
          ENNReal.ofReal ((t - s) ^ 2)) := fun t s => by
      have h1 : (fun x' : Bdry n =>
          ENNReal.ofReal ((approxSeq n k (x', t) - approxSeq n k (x', s)) ^ 2)) =
          fun x' : Bdry n => ENNReal.ofReal ((bdryBump n x') ^ 2) *
            ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) := by
        ext x'; dsimp only [approxSeq]
        rw [← mul_sub, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [h1, lintegral_mul_const _ hgm, mul_div_assoc G _ _]
    unfold h12SeminormSq
    simp_rw [hslice]
    have hpull : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        G * (ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) /
          ENNReal.ofReal ((t - s) ^ 2))) =
        G * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) /
            ENNReal.ofReal ((t - s) ^ 2) := by
      have hfc : Continuous (logCutoff M) := (logCutoff_contDiff hMp).continuous
      have hm_s : ∀ t : ℝ, Measurable (fun s : ℝ =>
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) /
            ENNReal.ofReal ((t - s) ^ 2)) := fun t =>
        (((continuous_const.sub hfc).pow 2).measurable.ennreal_ofReal).div
          (((continuous_const.sub continuous_id).pow 2).measurable.ennreal_ofReal)
      have hm_t : Measurable (fun t : ℝ => ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal ((logCutoff M t - logCutoff M s) ^ 2) /
            ENNReal.ofReal ((t - s) ^ 2)) :=
        Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
          ((((hfc.comp continuous_fst).sub (hfc.comp continuous_snd) |>.pow 2).measurable
            |>.ennreal_ofReal).div
            (((continuous_fst.sub continuous_snd).pow 2).measurable.ennreal_ofReal))
      simp_rw [lintegral_const_mul G (hm_s _)]
      exact lintegral_const_mul G hm_t
    rw [hpull]
    exact mul_le_mul_right (logCutoff_gagliardo_le hB0 hB hM) G
  calc h12NormSq n (approxSeq n k)
      ≤ G * ENNReal.ofReal (1 / M) + G * ENNReal.ofReal (648 * B ^ 2 / M) :=
        add_le_add hl2 hsemi
    _ = G * ENNReal.ofReal ((1 + 648 * B ^ 2) / M) := by
        rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

lemma approxSeq_memH12 (n : ℕ) (k : ℕ) : MemH12HalfLineL2 n (approxSeq n k) := by
  rcases smoothTransition_deriv_bound with ⟨B, hB0, hB⟩
  have hbound := approxSeq_normSq_le n hB0 hB k
  have hfin : h12NormSq n (approxSeq n k) < ⊤ :=
    lt_of_le_of_lt hbound (ENNReal.mul_lt_top (bdryBump_l2_lt_top n) ENNReal.ofReal_lt_top)
  have hl2_fin : (∫⁻ x in HalfSpace n, ENNReal.ofReal ((approxSeq n k x) ^ 2)) < ⊤ :=
    lt_of_le_of_lt le_self_add hfin
  have hsemi_fin : h12SeminormSq n (approxSeq n k) < ⊤ :=
    lt_of_le_of_lt le_add_self hfin
  have hMp : 0 < (k : ℝ) + 1 := by positivity
  have hcont : Continuous (approxSeq n k) :=
    ((bdryBump_contDiff n).continuous.comp continuous_fst).mul
      ((logCutoff_contDiff hMp).continuous.comp continuous_snd)
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, hsemi_fin⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, one_div]
  have heq : ∀ x : Bdry n × ℝ, ‖approxSeq n k x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((approxSeq n k x) ^ 2) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num), Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hl2_fin.ne

lemma zero_memH12 (n : ℕ) : MemH12HalfLineL2 n (0 : Bdry n × ℝ → ℝ) :=
  ⟨MemLp.zero, by simp [h12SeminormSq]⟩

lemma approxSeq_h12Tendsto_zero (n : ℕ) :
    H12Tendsto n (approxSeq n) 0 := by
  rcases smoothTransition_deriv_bound with ⟨B, hB0, hB⟩
  let G : ℝ≥0∞ := ∫⁻ x' : Bdry n, ENNReal.ofReal ((bdryBump n x') ^ 2)
  have hG_fin : G ≠ ⊤ := (bdryBump_l2_lt_top n).ne
  have hreal : Tendsto (fun k : ℕ => (1 + 648 * B ^ 2) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := 1 + 648 * B ^ 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h0
    exact h0.congr fun k => by ring
  have henn : Tendsto
      (fun k : ℕ => G * ENNReal.ofReal ((1 + 648 * B ^ 2) / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + 648 * B ^ 2) / ((k : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rw [ENNReal.ofReal_zero] at h0
      exact h0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr hG_fin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henn
    (fun _ => bot_le) (fun k => ?_)
  simpa only [sub_zero] using approxSeq_normSq_le n hB0 hB k

/-! ## Failure of both boundary trace and normal-derivative pairing on `H^{1/2}` -/

/-- For every `n`, the boundary trace `v |-> v(., 0)` admits no `H^{1/2}`-continuous extension
from `C_c^infty(closure Omega)` to `L^2(R^{n-1})`. -/
theorem no_h12Continuous_trace (n : ℕ) :
    ¬ ∃ trace0 : (Bdry n × ℝ → ℝ) → Lp ℝ 2 (volume : Measure (Bdry n)),
        H12SeqContinuous n trace0 ∧
        ∀ v, IsSmoothCompactClosedHalfSpace n v →
          (trace0 v : Bdry n → ℝ) =ᵐ[volume] fun x' => v (x', 0) := by
  rintro ⟨trace0, hcont, hext⟩
  have hlim : Tendsto (fun k : ℕ => trace0 (approxSeq n k)) atTop (𝓝 (trace0 0)) :=
    hcont (approxSeq n) 0 (approxSeq_memH12 n) (zero_memH12 n) (approxSeq_h12Tendsto_zero n)
  have hae_k : ∀ k : ℕ, (trace0 (approxSeq n k) : Bdry n → ℝ) =ᵐ[volume] bdryBump n := fun k => by
    refine (hext (approxSeq n k) (approxSeq_smoothCompact n k)).trans (Eventually.of_forall ?_)
    intro x'; simp [approxSeq, logCutoff_zero]
  have hconst : ∀ k : ℕ, trace0 (approxSeq n k) = trace0 (approxSeq n 0) := fun k =>
    Lp.ext ((hae_k k).trans (hae_k 0).symm)
  have hlim' : Tendsto (fun _ : ℕ => trace0 (approxSeq n 0)) atTop (𝓝 (trace0 0)) :=
    hlim.congr fun k => hconst k
  have heq : trace0 (approxSeq n 0) = trace0 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim'
  have hae0 : (trace0 0 : Bdry n → ℝ) =ᵐ[volume] (0 : Bdry n → ℝ) :=
    hext 0 (zero_smoothCompact n)
  have hbump0 : bdryBump n =ᵐ[volume] (0 : Bdry n → ℝ) :=
    (hae_k 0).symm.trans (by rw [heq]; exact hae0)
  exact bdryBump_not_ae_zero n hbump0

/-- Test function `phi(x', t) = bdryBump n x' * smoothTransition (2 - t) * smoothTransition (2 + t)`
in `C_c^infty(closure Omega)`, equal to `bdryBump n x'` for all `t in [-1, 1]`. -/
def plateauTest (n : ℕ) (x : Bdry n × ℝ) : ℝ :=
  bdryBump n x.1 * (Real.smoothTransition (2 - x.2) * Real.smoothTransition (2 + x.2))

lemma plateauTest_smoothCompact (n : ℕ) :
    IsSmoothCompactClosedHalfSpace n (plateauTest n) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (plateauTest n) :=
    ((bdryBump_contDiff n).comp contDiff_fst).mul
      ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_snd)))
  refine ⟨⟨plateauTest n, hcd, fun _ _ => rfl⟩, ?_⟩
  let K : Set (Bdry n × ℝ) := Metric.closedBall (0 : Bdry n) 2 ×ˢ Icc (0 : ℝ) 2
  have hKc : IsCompact K := (isCompact_closedBall 0 2).prod isCompact_Icc
  refine hKc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKc.isClosed)
  rintro ⟨x', t⟩ ⟨(ht0 : 0 ≤ t), hne⟩
  refine ⟨?_, ht0, ?_⟩
  · by_contra hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hne (by simp [plateauTest, bdryBump_eq_zero_of_norm n hx.le])
  · by_contra ht2
    push Not at ht2
    have hz : Real.smoothTransition (2 - t) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hne (by simp [plateauTest, hz])

/-- For every `n`, even without assuming a boundary trace operator, the normal-derivative pairing
`v |-> integral_Omega (d_{x_n} v, v) * phi` fails to extend `H^{1/2}`-continuously from
`C_c^infty(closure Omega)` to `H^{1/2}((0, +infty), L^2(R^{n-1}))`. -/
theorem no_h12Continuous_derivPair (n : ℕ) :
    ¬ ∃ derivPair : (Bdry n × ℝ → ℝ) → (Bdry n × ℝ → ℝ) → ℝ,
        ∀ φ, IsSmoothCompactClosedHalfSpace n φ →
          H12SeqContinuous n (derivPair φ) ∧
          ∀ v, IsSmoothCompactClosedHalfSpace n v →
            derivPair φ v = ∫ x in HalfSpace n, normalDeriv n v x * v x * φ x := by
  rintro ⟨derivPair, hdp⟩
  obtain ⟨hcont, hext⟩ := hdp (plateauTest n) (plateauTest_smoothCompact n)
  have hlim : Tendsto (fun k : ℕ => derivPair (plateauTest n) (approxSeq n k))
      atTop (𝓝 (derivPair (plateauTest n) 0)) :=
    hcont (approxSeq n) 0 (approxSeq_memH12 n) (zero_memH12 n) (approxSeq_h12Tendsto_zero n)
  have hdp0 : derivPair (plateauTest n) 0 = 0 := by
    rw [hext 0 (zero_smoothCompact n)]
    simp
  have hg3_int : Integrable (fun x' : Bdry n => (bdryBump n x') ^ 3) volume := by
    have hgc : Continuous (fun x' : Bdry n => (bdryBump n x') ^ 3) :=
      (bdryBump_contDiff n).continuous.pow 3
    have hcs : HasCompactSupport (fun x' : Bdry n => (bdryBump n x') ^ 3) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Bdry n) 2) fun x' hx' => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx'
      simp [bdryBump_eq_zero_of_norm n hx'.le]
    exact hgc.integrable_of_hasCompactSupport hcs
  have hg3_pos : 0 < ∫ x' : Bdry n, (bdryBump n x') ^ 3 := by
    rw [integral_pos_iff_support_of_nonneg (fun x' => pow_nonneg (bdryBump_nonneg n x') 3) hg3_int]
    have hopen : IsOpen (Function.support fun x' : Bdry n => (bdryBump n x') ^ 3) :=
      ((bdryBump_contDiff n).continuous.pow 3).isOpen_support
    exact hopen.measure_pos volume ⟨0, by simp [bdryBump_zero]⟩
  have hval : ∀ k : ℕ, derivPair (plateauTest n) (approxSeq n k) =
      -(1 / 2 : ℝ) * ∫ x' : Bdry n, (bdryBump n x') ^ 3 := fun k => by
    let M : ℝ := (k : ℝ) + 1
    have hMp : 0 < M := by dsimp only [M]; positivity
    let f : ℝ → ℝ := logCutoff M
    have hfc : ContDiff ℝ (⊤ : ℕ∞) f := logCutoff_contDiff hMp
    have hf_int : IntegrableOn (fun t : ℝ => deriv f t * f t *
        (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) (Ioi 0) volume := by
      have hcc : Continuous (fun t : ℝ => deriv f t * f t *
          (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) :=
        ((hfc.continuous_deriv (by simp)).mul hfc.continuous).mul
          ((Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)).mul
            (Real.smoothTransition.continuous.comp (continuous_const.add continuous_id)))
      have hcs : HasCompactSupport (fun t : ℝ => deriv f t * f t *
          (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) := by
        refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht => ?_
        rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; exact ht (by rw [h]; constructor <;> norm_num))
          with hlt | hgt
        · have ht2 : t < -2 := by by_contra h; exact ht ⟨by linarith, by linarith⟩
          simp [Real.smoothTransition.zero_of_nonpos (show 2 + t ≤ 0 by linarith)]
        · have ht2 : 2 < t := by by_contra h; exact ht ⟨by linarith, by linarith⟩
          simp [Real.smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith)]
      exact (hcc.integrable_of_hasCompactSupport hcs).integrableOn
    have h1d : (∫ t in Ioi (0 : ℝ), deriv f t * f t *
        (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) = -(1 / 2 : ℝ) := by
      have hsplit : (∫ t in Ioi (0 : ℝ), deriv f t * f t *
          (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) =
          ∫ t in Ioc (0 : ℝ) 1, deriv f t * f t := by
        have hsupp : ∀ t : ℝ, 1 < t → deriv f t * f t *
            (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)) = 0 := fun t ht => by
          have hz : f t = 0 :=
            logCutoff_eq_zero hMp ((Real.exp_le_one_iff.mpr (by linarith)).trans ht.le)
          simp [hz]
        have hun : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
          ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun h => (le_or_gt t 1).imp (fun h' => ⟨h, h'⟩) id,
            fun h => h.elim And.left (lt_trans zero_lt_one)⟩
        have htail0 : (∫ t in Ioi (1 : ℝ), deriv f t * f t *
            (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))) = 0 :=
          (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => hsupp t ht).trans
            (integral_zero ℝ ℝ)
        rw [hun, setIntegral_union (disjoint_iff_inf_le.mpr fun t ⟨h1, (h2 : 1 < t)⟩ =>
            not_lt.mpr h1.2 h2) measurableSet_Ioi (hf_int.mono_set Ioc_subset_Ioi_self)
            (hf_int.mono_set (fun t (ht : 1 < t) => lt_trans zero_lt_one ht)),
          htail0, add_zero]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ⟨ht0, ht1⟩ => ?_
        rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - t),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + t), mul_one, mul_one]
      rw [hsplit, ← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ t : ℝ, HasDerivAt (fun s => (1 / 2 : ℝ) * (f s) ^ 2) (deriv f t * f t) t := by
        intro t
        have hdf : HasDerivAt f (deriv f t) t :=
          (hfc.differentiable (by simp) t).hasDerivAt
        exact ((hdf.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hci : IntervalIntegrable (fun t => deriv f t * f t) volume 0 1 :=
        ((hfc.continuous_deriv (by simp)).mul
          hfc.continuous).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hci]
      have hf1 : f 1 = 0 :=
        logCutoff_eq_zero hMp (Real.exp_le_one_iff.mpr (by linarith))
      have hf0 : f 0 = 1 := logCutoff_zero M
      rw [hf1, hf0]; norm_num
    rw [hext (approxSeq n k) (approxSeq_smoothCompact n k)]
    have hprod : volume.restrict (HalfSpace n) =
        (volume : Measure (Bdry n)).prod (volume.restrict (Ioi (0 : ℝ))) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure (Bdry n))), Measure.prod_restrict]
      congr 1; ext ⟨x', t⟩; simp [HalfSpace]
    have hrew : ∀ x : Bdry n × ℝ,
        normalDeriv n (approxSeq n k) x * approxSeq n k x * plateauTest n x =
          (bdryBump n x.1) ^ 3 * (deriv f x.2 * f x.2 *
            (Real.smoothTransition (2 - x.2) * Real.smoothTransition (2 + x.2))) := by
      rintro ⟨x', t⟩
      have hnd : normalDeriv n (approxSeq n k) (x', t) = bdryBump n x' * deriv f t := by
        unfold normalDeriv approxSeq
        have hdf : DifferentiableAt ℝ f t :=
          hfc.differentiable (by simp) t
        exact ((hdf.hasDerivAt.const_mul (bdryBump n x')).deriv)
      rw [hnd]; dsimp only [approxSeq, plateauTest, f, M]; ring
    have hcongr : (∫ x in HalfSpace n,
        normalDeriv n (approxSeq n k) x * approxSeq n k x * plateauTest n x) =
        ∫ x in HalfSpace n, (bdryBump n x.1) ^ 3 * (deriv f x.2 * f x.2 *
          (Real.smoothTransition (2 - x.2) * Real.smoothTransition (2 + x.2))) :=
      integral_congr_ae (Eventually.of_forall hrew)
    rw [hcongr, hprod, integral_prod_mul (fun x' : Bdry n => (bdryBump n x') ^ 3)
      (fun t : ℝ => deriv f t * f t *
        (Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t))), h1d]
    ring
  simp_rw [hval, hdp0] at hlim
  have heq : -(1 / 2 : ℝ) * (∫ x' : Bdry n, (bdryBump n x') ^ 3) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- For every `n`, the Green formula fails on `H^{1/2}((0, +infty), L^2(R^{n-1}))`. -/
theorem not_greenFormulaOnH12 (n : ℕ) : ¬ GreenFormulaOnH12 n := by
  rintro ⟨trace0, _, hcont, hext, _, _⟩
  exact no_h12Continuous_trace n ⟨trace0, hcont, hext⟩

theorem disproof_main : ¬ (type_of% @OMA.S_mo_156542.main) := fun h =>
  not_greenFormulaOnH12 2 (h 2 (by omega))

end Mo156542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156542.main) :=
  Mo156542.disproof_main
