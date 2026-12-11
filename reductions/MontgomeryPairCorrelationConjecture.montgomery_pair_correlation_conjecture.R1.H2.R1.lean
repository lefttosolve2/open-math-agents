import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UrysohnsLemma

-- Credit: @zainhash
-- The parent reduction supplies the finite-ordinate support.

/-!
An upper bound on rational closed positive-spacing intervals yields an
upper bound for nonnegative tests on the outer half-line. A rational
partition handles a compact part, and the next moment bounds the tail.
Polynomial multiples of a positive probe then amplify any deficit on
a compact interval strictly above one, while the contribution below one
stays bounded. Inner and outer continuous tests recover both limit bounds.
-/

open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1

open MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

theorem pairMass_finite (T : ℝ) : IsFiniteMeasure ((∑ x ∈ (finite_ordinate_support T).toFinset,
     ∑ y ∈ (finite_ordinate_support T).toFinset,
        ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) *
          zetaCriticalZeroMultiplicity y) / ((T / (2 * Real.pi)) * Real.log T)) / 2) •
          Measure.dirac |(y - x) / (2 * Real.pi / Real.log T)|)) := by
  constructor
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.sum_lt_top.mpr
    (fun _ _ => ENNReal.ofReal_lt_top))

theorem pairMass_integrable (T : ℝ) (f : ℝ → ℝ) : Integrable f ((∑ x ∈ (finite_ordinate_support T).toFinset,
     ∑ y ∈ (finite_ordinate_support T).toFinset,
        ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) *
          zetaCriticalZeroMultiplicity y) / ((T / (2 * Real.pi)) * Real.log T)) / 2) •
          Measure.dirac |(y - x) / (2 * Real.pi / Real.log T)|)) := by
  refine integrable_finsetSum_measure.2 (fun x _ => integrable_finsetSum_measure.2 (fun y _ => ?_))
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem pairMass_nonneg_support (T : ℝ) : ∀ᵐ x ∂(∑ x ∈ (finite_ordinate_support T).toFinset,
     ∑ y ∈ (finite_ordinate_support T).toFinset,
        ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) *
          zetaCriticalZeroMultiplicity y) / ((T / (2 * Real.pi)) * Real.log T)) / 2) •
          Measure.dirac |(y - x) / (2 * Real.pi / Real.log T)|), 0 ≤ x := by
  rw [ae_iff]
  simp only [Measure.finsetSum_apply, Measure.smul_apply]
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  rw [Measure.dirac_apply, indicator_of_notMem (by
    simpa only [mem_ofPred_eq, not_not] using abs_nonneg (((y - x) / (2 * Real.pi / Real.log T)))), smul_zero]

private theorem window_as_sum (T x l u : ℝ) :
    Complex.zeroCountOn riemannZeta
      {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc 0 T ∧ l ≤ z.im - x ∧ z.im - x ≤ u} =
    ∑ y ∈ (finite_ordinate_support T).toFinset, if l ≤ y - x ∧ y - x ≤ u then zetaCriticalZeroMultiplicity y else 0 := by
  let e : ℝ ↪ ℂ :=
    ⟨fun y => (1 / 2 : ℂ) + Complex.I * (y : ℂ), fun _ _ h =>
      by simpa using congrArg Complex.im h⟩
  have eim (y : ℝ) : (e y).im = y := by simp [e]
  have ere (y : ℝ) : (e y).re = 1 / 2 := by simp [e]
  have einv {z : ℂ} (hz : z.re = 1 / 2) : e z.im = z := by
    apply Complex.ext
    · rw [ere, hz]
    · exact eim _
  have em (y : ℝ) : analyticOrderNatAt riemannZeta (e y) = zetaCriticalZeroMultiplicity y := by
    rw [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton]
    rfl
  let region := {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc 0 T ∧ l ≤ z.im - x ∧ z.im - x ≤ u}
  let f := region.indicator (analyticOrderNatAt riemannZeta)
  have hs : Function.support f ⊆ ↑(((finite_ordinate_support T).toFinset).map e) := by
    intro z hz
    have hf : f z ≠ 0 := hz
    have hreg : z ∈ region := by
      by_contra hn
      exact hf (indicator_of_notMem hn _)
    have hord : analyticOrderNatAt riemannZeta z ≠ 0 := by simpa [f, hreg] using hf
    have hm : z.im ∈ (finite_ordinate_support T).toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hreg.2.1, by rwa [← em, einv hreg.1]⟩
    exact Finset.mem_map.mpr ⟨z.im, hm, einv hreg.1⟩
  change (∑ᶠ z ∈ region, analyticOrderNatAt riemannZeta z) = _
  rw [finsum_mem_def, finsum_eq_finsetSum_of_support_subset f hs, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y hy
  have hyT : y ∈ Ioc 0 T := ((Set.Finite.mem_toFinset _).mp hy).1
  simp only [f, region, Set.indicator, Set.mem_ofPred, ere, eim, hyT, true_and, em]

private theorem count_as_sum (T a b : ℝ) :
    zetaPairCorrelationCount T a b =
      ∑ x ∈ (finite_ordinate_support T).toFinset, ∑ y ∈ (finite_ordinate_support T).toFinset,
      if 2 * Real.pi * a / Real.log T ≤ y - x ∧
        y - x ≤ 2 * Real.pi * b / Real.log T then zetaCriticalZeroMultiplicity x * zetaCriticalZeroMultiplicity y else 0 := by
  unfold zetaPairCorrelationCount
  simp_rw [window_as_sum]
  let g (x : ℝ) := zetaCriticalZeroMultiplicity x * ∑ y ∈ (finite_ordinate_support T).toFinset,
    if 2 * Real.pi * a / Real.log T ≤ y - x ∧
      y - x ≤ 2 * Real.pi * b / Real.log T then zetaCriticalZeroMultiplicity y else 0
  have hs : Function.support ((Ioc 0 T).indicator g) ⊆ ↑((finite_ordinate_support T).toFinset) := by
    intro x hx
    have hne : (Ioc 0 T).indicator g x ≠ 0 := hx
    have hin : x ∈ Ioc 0 T := by
      by_contra hn
      exact hne (indicator_of_notMem hn _)
    have hm : zetaCriticalZeroMultiplicity x ≠ 0 := by
      intro hm
      exact hne (by simp [g, hin, hm])
    exact Set.Finite.mem_toFinset _ |>.mpr ⟨hin, hm⟩
  change (∑ᶠ x ∈ Ioc 0 T, g x) = _
  rw [finsum_mem_def, finsum_eq_finsetSum_of_support_subset _ hs]
  apply Finset.sum_congr rfl
  intro x hx
  rw [indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx).1]
  simp only [g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> simp

private theorem count_scaled {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    (zetaPairCorrelationCount T a b : ℝ) / ((T / (2 * Real.pi)) * Real.log T) =
      ∑ x ∈ (finite_ordinate_support T).toFinset, ∑ y ∈ (finite_ordinate_support T).toFinset,
        (((zetaCriticalZeroMultiplicity x : ℝ) * zetaCriticalZeroMultiplicity y) /
          ((T / (2 * Real.pi)) * Real.log T)) * (Icc a b).indicator (fun _ => (1 : ℝ)) (((y - x) / (2 * Real.pi / Real.log T))) := by
  have hscale : 0 < 2 * Real.pi / Real.log T :=
    div_pos (by positivity) (Real.log_pos hT)
  rw [count_as_sum]
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hc :
      ((y - x) / (2 * Real.pi / Real.log T)) ∈ Icc a b ↔
        (2 * Real.pi * a / Real.log T ≤ y - x ∧
          y - x ≤ 2 * Real.pi * b / Real.log T) := by
    rw [mem_Icc, le_div_iff₀ hscale, div_le_iff₀ hscale]
    rw [show a * (2 * Real.pi / Real.log T) = 2 * Real.pi * a / Real.log T by ring,
      show b * (2 * Real.pi / Real.log T) = 2 * Real.pi * b / Real.log T by ring]
  simp only [Set.indicator, hc]
  split_ifs <;> simp

private theorem abs_test_eq_add {a b : ℝ} (ha : 0 < a) (d : ℝ) :
    (Icc a b).indicator (fun _ => (1 : ℝ)) |d| =
      (Icc a b).indicator (fun _ => (1 : ℝ)) d +
        (Icc a b).indicator (fun _ => (1 : ℝ)) (-d) := by
  rcases le_total 0 d with hd | hd
  · have hnd : -d ∉ Icc a b := fun h => (not_le_of_gt (by linarith : -d < a)) h.1
    rw [abs_of_nonneg hd, indicator_of_notMem hnd, add_zero]
  · have hnd : d ∉ Icc a b := fun h => (not_le_of_gt (by linarith : d < a)) h.1
    rw [abs_of_nonpos hd, indicator_of_notMem hnd, zero_add]

theorem pairMass_closed_eq {T a b : ℝ} (hT : 1 < T) (ha : 0 < a) :
    ((∑ x ∈ (finite_ordinate_support T).toFinset,
     ∑ y ∈ (finite_ordinate_support T).toFinset,
        ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) *
          zetaCriticalZeroMultiplicity y) / ((T / (2 * Real.pi)) * Real.log T)) / 2) •
          Measure.dirac |(y - x) / (2 * Real.pi / Real.log T)|)).real (Icc a b) = (zetaPairCorrelationCount T a b : ℝ) / ((T / (2 * Real.pi)) * Real.log T) := by
  have hnorm : 0 < ((T / (2 * Real.pi)) * Real.log T) := by
    exact mul_pos (div_pos (by linarith) (by positivity)) (Real.log_pos hT)
  have hw (x y : ℝ) : 0 ≤ (((zetaCriticalZeroMultiplicity x : ℝ) * zetaCriticalZeroMultiplicity y) /
          ((T / (2 * Real.pi)) * Real.log T)) / 2 := by
    exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hnorm.le)
      (by norm_num)
  rw [measureReal_def]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc,
    smul_eq_mul]
  have hfinite (x y : ℝ) :
      (ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) * zetaCriticalZeroMultiplicity y) /
          ((T / (2 * Real.pi)) * Real.log T)) / 2) *
        (Icc a b).indicator (1 : ℝ → ℝ≥0∞) |((y - x) / (2 * Real.pi / Real.log T))|) ≠ ∞ := by
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    by_cases hy : |((y - x) / (2 * Real.pi / Real.log T))| ∈ Icc a b <;> simp [hy]
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.sum_ne_top.2 (fun y _ => hfinite x y))]
  simp_rw [ENNReal.toReal_sum (fun y _ => hfinite _ y), ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw _ _)]
  have hreal (d : ℝ) :
      ((Icc a b).indicator (1 : ℝ → ℝ≥0∞) d).toReal =
        (Icc a b).indicator (fun _ => (1 : ℝ)) d := by
    by_cases hd : d ∈ Icc a b <;> simp [hd]
  simp_rw [hreal, abs_test_eq_add ha, mul_add, Finset.sum_add_distrib]
  have hswap : (∑ x ∈ (finite_ordinate_support T).toFinset, ∑ y ∈ (finite_ordinate_support T).toFinset,
      (((zetaCriticalZeroMultiplicity x : ℝ) * zetaCriticalZeroMultiplicity y) /
          ((T / (2 * Real.pi)) * Real.log T)) / 2 * (Icc a b).indicator (fun _ => (1 : ℝ)) (-((y - x) / (2 * Real.pi / Real.log T)))) =
      ∑ x ∈ (finite_ordinate_support T).toFinset, ∑ y ∈ (finite_ordinate_support T).toFinset,
        (((zetaCriticalZeroMultiplicity x : ℝ) * zetaCriticalZeroMultiplicity y) /
          ((T / (2 * Real.pi)) * Real.log T)) / 2 * (Icc a b).indicator (fun _ => (1 : ℝ)) (((y - x) / (2 * Real.pi / Real.log T))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [show -((x - y) / (2 * Real.pi / Real.log T)) = ((y - x) / (2 * Real.pi / Real.log T)) by ring]
    rw [mul_comm (zetaCriticalZeroMultiplicity y : ℝ) (zetaCriticalZeroMultiplicity x)]
  rw [hswap, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [count_scaled hT]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem kernel_continuous : Continuous guePairKernel := by
  unfold guePairKernel
  fun_prop

theorem modelMass_locallyFinite : IsLocallyFiniteMeasure (((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x))) := by
  have hd : (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (guePairKernel x)) ≤ volume.restrict (Ici (0 : ℝ)) := by
    calc
      _ ≤ (volume.restrict (Ici (0 : ℝ))).withDensity (fun _ => 1) := by
        apply withDensity_mono
        filter_upwards with x
        exact ENNReal.ofReal_le_one.mpr (guePairKernel_even_and_mem_Icc x).2.2
      _ = _ := withDensity_one
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ (by norm_num)
  constructor
  intro x
  obtain ⟨s, hs, hv⟩ := (volume : Measure ℝ).finiteAt_nhds x
  refine ⟨s, hs, ?_⟩
  rw [Measure.add_apply]
  refine ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ?_⟩
  exact ((Measure.le_iff'.mp hd) s).trans_lt ((Measure.restrict_apply_le _ _).trans_lt hv)

theorem modelMass_closed_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ((((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x)))).real (Icc a b) = ∫ x in a..b, guePairKernel x := by
  have hz : (0 : ℝ) ∉ Icc a b := fun h => (not_le_of_gt ha) h.1
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem hz,
    smul_zero, zero_add, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  rw [inter_eq_left.mpr (show Icc a b ⊆ Ici (0 : ℝ) from fun _ hx => ha.le.trans hx.1)]
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => (guePairKernel_even_and_mem_Icc x).2.1))
    kernel_continuous.aestronglyMeasurable]
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem modelMass_singleton (x : ℝ) (hx : 1 ≤ x) : ((((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x)))).real {x} = 0 := by
  rw [← Icc_self, modelMass_closed_eq (zero_lt_one.trans_le hx) le_rfl, intervalIntegral.integral_same]

theorem modelMass_shell {l a b u : ℝ} (hl : 1 ≤ l) (hla : l ≤ a)
    (hab : a ≤ b) (hbu : b ≤ u) :
    ((((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x)))).real (Icc l u) ≤ ((((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x)))).real (Icc a b) + (a - l) + (u - b) := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl
  rw [modelMass_closed_eq hp (hla.trans (hab.trans hbu)),
    modelMass_closed_eq (hp.trans_le hla) hab]
  have hsplit :
      (∫ x in l..u, guePairKernel x) =
        (∫ x in l..a, guePairKernel x) + (∫ x in a..b, guePairKernel x) +
        (∫ x in b..u, guePairKernel x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (kernel_continuous.intervalIntegrable _ _) (kernel_continuous.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (kernel_continuous.intervalIntegrable _ _) (kernel_continuous.intervalIntegrable _ _)]
  rw [hsplit]
  have hle {x y : ℝ} (hxy : x ≤ y) : (∫ z in x..y, guePairKernel z) ≤ y - x := by
    simpa using intervalIntegral.integral_mono (μ := volume) hxy
      (kernel_continuous.intervalIntegrable x y) intervalIntegrable_const
      (fun z => (guePairKernel_even_and_mem_Icc z).2.2)
  linarith [hle hla, hle hbu]

theorem probe_nonneg {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ) (x : ℝ) :
    0 ≤ (x ^ (2 * n) * p x) := by
  rw [pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hp x)

/-- An outer test may be multiplied by an arbitrarily large constant while
remaining below a moment probe. The probe stays bounded by its zeroth moment
on the inner interval. -/
theorem exterior_test_tendsto
    {μ : ℝ → Measure ℝ} {ν : Measure ℝ} {p g : ℝ → ℝ}
    (hμ : ∀ T, ∀ᵐ x ∂μ T, 0 ≤ x)
    (hp : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    (hμint : ∀ T n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) (μ T))
    (hνint : ∀ n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ν)
    (hmoment : ∀ n, Tendsto (fun T => ∫ x, (x ^ (2 * n) * p x) ∂μ T) atTop
      (𝓝 (∫ x, (x ^ (2 * n) * p x) ∂ν)))
    (hupper : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∃ (C : ℝ) (n : ℕ), ∀ x, f x ≤ C * (x ^ (2 * n) * p x)) →
      ∀ ε > 0, ∀ᶠ T in atTop, (∫ x in Ici 1, f x ∂μ T) ≤
        (∫ x in Ici 1, f x ∂ν) + ε)
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {a A : ℝ}
    (ha : 1 < a) (hA : 0 < A) (hcut : ∀ x < a, g x = 0)
    (hgp : ∀ x, g x ≤ A * p x) :
    Tendsto (fun T => ∫ x, g x ∂μ T) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hprobe0 (x : ℝ) : (x ^ (2 * 0) * p x) = p x := by simp
  have hg_int (ρ : Measure ℝ) (hρ : Integrable ((fun x : ℝ => x ^ (2 * 0) * p x)) ρ) : Integrable g ρ :=
    (hρ.const_mul A).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [hprobe0, Real.norm_of_nonneg (hg0 x)] using hgp x)
  have hgrestrict (ρ : Measure ℝ) : (∫ x in Ici 1, g x ∂ρ) = ∫ x, g x ∂ρ := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1
    funext x
    by_cases hx : x ∈ Ici (1 : ℝ)
    · simp [hx]
    · rw [indicator_of_notMem hx, hcut x]
      exact (lt_of_not_ge (fun h => hx h)).trans ha
  rw [tendsto_order]
  constructor
  · intro b hb
    let ε := (∫ x, g x ∂ν) - b
    have hε : 0 < ε := sub_pos.mpr hb
    let B := (∫ x, (x ^ (2 * 0) * p x) ∂ν) + 1
    have hB : ∀ᶠ T in atTop, (∫ x, (x ^ (2 * 0) * p x) ∂μ T) ≤ B := by
      have hlt : (∫ x, (x ^ (2 * 0) * p x) ∂ν) < B := by dsimp [B]; linarith
      exact (tendsto_order.mp (hmoment 0)).2 B hlt |>.mono fun _ h => h.le
    have ha2 : 1 < a ^ 2 := by nlinarith
    have hpow := tendsto_pow_atTop_atTop_of_one_lt ha2
    obtain ⟨n, hn⟩ := (hpow.eventually_ge_atTop (A * (2 * (B + 1) / ε))).exists
    let c := a ^ (2 * n) / A
    have hc : 0 < c := by dsimp [c]; positivity
    have hcB : B < c * ε / 2 := by
      rw [← pow_mul] at hn
      have hle : 2 * (B + 1) / ε ≤ c := (le_div_iff₀ hA).2 (by simpa [mul_comm] using hn)
      have hmul := (div_le_iff₀ hε).1 hle
      linarith
    have hpg (x : ℝ) : c * g x ≤ (x ^ (2 * n) * p x) := by
      by_cases hx : x < a
      · simpa [hcut x hx] using probe_nonneg hp0 n x
      · have hx' := le_of_not_gt hx
        have hpa : a ^ (2 * n) ≤ x ^ (2 * n) :=
          pow_le_pow_left₀ (by linarith) hx' _
        calc
          c * g x ≤ c * (A * p x) := mul_le_mul_of_nonneg_left (hgp x) hc.le
          _ = a ^ (2 * n) * p x := by dsimp [c]; field_simp
          _ ≤ (x ^ (2 * n) * p x) := mul_le_mul_of_nonneg_right hpa (hp0 x)
    let f := fun x => (x ^ (2 * n) * p x) - c * g x
    have hf : Continuous f := ((continuous_id.pow _).mul hp).sub (continuous_const.mul hg)
    have hf0 (x : ℝ) : 0 ≤ f x := sub_nonneg.mpr (hpg x)
    have hfup (x : ℝ) : f x ≤ (x ^ (2 * n) * p x) :=
      sub_le_self _ (mul_nonneg hc.le (hg0 x))
    have hf_int (ρ : Measure ℝ) (hρ : Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ρ)
        (hρ0 : Integrable ((fun x : ℝ => x ^ (2 * 0) * p x)) ρ) : Integrable f ρ :=
      hρ.sub ((hg_int ρ hρ0).const_mul c)
    have hνouter : (∫ x in Ici 1, f x ∂ν) ≤
        (∫ x, (x ^ (2 * n) * p x) ∂ν) - c * (∫ x, g x ∂ν) := by
      rw [← integral_indicator measurableSet_Ici, ← integral_const_mul,
        ← integral_sub (hνint n) ((hg_int ν (hνint 0)).const_mul c)]
      apply integral_mono ((hf_int ν (hνint n) (hνint 0)).indicator measurableSet_Ici)
        (hf_int ν (hνint n) (hνint 0))
      intro x
      by_cases hx : x ∈ Ici (1 : ℝ)
      · simp [hx]
      · simpa [hx] using hf0 x
    have hμbalance (T : ℝ) : (∫ x, (x ^ (2 * n) * p x) ∂μ T) =
        (∫ x, (Iio 1).indicator ((fun x : ℝ => x ^ (2 * n) * p x)) x ∂μ T) +
          (∫ x in Ici 1, f x ∂μ T) + c * (∫ x, g x ∂μ T) := by
      have hleft : Integrable ((Iio 1).indicator ((fun x : ℝ => x ^ (2 * n) * p x))) (μ T) :=
        (hμint T n).indicator measurableSet_Iio
      have hright : Integrable ((Ici 1).indicator f) (μ T) :=
        (hf_int (μ T) (hμint T n) (hμint T 0)).indicator measurableSet_Ici
      have hsum : Integrable (fun x => (Iio 1).indicator ((fun x : ℝ => x ^ (2 * n) * p x)) x +
          (Ici 1).indicator f x) (μ T) := hleft.add hright
      rw [← integral_indicator measurableSet_Ici, ← integral_const_mul,
        ← integral_add hleft hright,
        ← integral_add hsum ((hg_int (μ T) (hμint T 0)).const_mul c)]
      congr 1
      funext x
      by_cases hx : x < 1
      · have hn : x ∉ Ici (1 : ℝ) := not_le.mpr hx
        simp [hx, hn, hcut x (hx.trans ha)]
      · have hge : x ∈ Ici (1 : ℝ) := le_of_not_gt hx
        simp [hx, hge, f]
    have hinner (T : ℝ) : (∫ x, (Iio 1).indicator ((fun x : ℝ => x ^ (2 * n) * p x)) x ∂μ T) ≤
        ∫ x, (x ^ (2 * 0) * p x) ∂μ T := by
      apply integral_mono_ae ((hμint T n).indicator measurableSet_Iio) (hμint T 0)
      filter_upwards [hμ T] with x hx
      simp only [Nat.mul_zero, pow_zero, one_mul]
      by_cases hlt : x < 1
      · simp only [indicator_of_mem (show x ∈ Iio (1 : ℝ) from hlt)]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hx hlt.le (n := 2 * n)) (hp0 x)
      · rw [indicator_of_notMem (show x ∉ Iio (1 : ℝ) from hlt)]
        exact hp0 x
    have hsmall : 0 < c * ε / 4 := by positivity
    have hmlo := (tendsto_order.mp (hmoment n)).1
      ((∫ x, (x ^ (2 * n) * p x) ∂ν) - c * ε / 4) (by linarith)
    filter_upwards [hB, hmlo, hupper f hf hf0 ⟨1, n, by simpa using hfup⟩ _ hsmall]
      with T hBT hmT hFT
    have hiT := (hinner T).trans hBT
    have hbal := hμbalance T
    have : c * (ε + b) = c * (∫ x, g x ∂ν) := by
      dsimp [ε]
      ring
    have hcb : c * b < c * (∫ x, g x ∂μ T) := by
      rw [mul_add] at this
      linarith
    exact lt_of_mul_lt_mul_left hcb hc.le
  · intro b hb
    have hε : 0 < (b - (∫ x, g x ∂ν)) / 2 := by linarith
    filter_upwards [hupper g hg hg0 ⟨A, 0, by simpa [hprobe0] using hgp⟩ _ hε] with T hT
    rw [hgrestrict (μ T), hgrestrict ν] at hT
    linarith

private theorem integral_split_grid {ρ : Measure ℝ} {f : ℝ → ℝ} {q : ℕ → ℝ}
    (hq : Monotone q)
    (hf : ∀ i j, IntegrableOn f (Ico (q i) (q j)) ρ) (N : ℕ) :
    (∫ x in Ico (q 0) (q N), f x ∂ρ) =
      ∑ i ∈ Finset.range N, ∫ x in Ico (q i) (q (i + 1)), f x ∂ρ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← setIntegral_union Ico_disjoint_Ico_same
      measurableSet_Ico (hf 0 N) (hf N (N + 1)),
      Ico_union_Ico_eq_Ico (hq (Nat.zero_le _)) (hq (Nat.le_succ _))]

private theorem compact_Ico_test_upper
    {μ : ℝ → Measure ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}
    [∀ T, IsFiniteMeasure (μ T)] [IsLocallyFiniteMeasure ν]
    (hupper : ∀ a b : ℚ, 1 ≤ a → a < b →
      ∀ ε > 0, ∀ᶠ T in atTop, (μ T).real (Icc (a : ℝ) (b : ℝ)) ≤
        ν.real (Ico (a : ℝ) (b : ℝ)) + ε)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfμ : ∀ T, Integrable f (μ T)) (hfν : Integrable f ν)
    {R : ℚ} (hR : 1 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (∫ x in Ico 1 (R : ℝ), f x ∂μ T) ≤
      (∫ x in Ico 1 (R : ℝ), f x ∂ν) + ε := by
  let V := ν.real (Ico 1 (R : ℝ))
  let δ := ε / (4 * (V + 1))
  have hV : 0 ≤ V := measureReal_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc 1 (R : ℝ)) hf.continuousOn) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (((R : ℝ) - 1) / η)
  have hRR : (1 : ℝ) < R := by exact_mod_cast hR
  have hNpos : (0 : ℝ) < N := (div_pos (by linarith) hη).trans hN
  have hNrat : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hwidth : ((R : ℝ) - 1) / N < η := by
    apply (div_lt_iff₀ hNpos).2
    simpa [mul_comm] using (div_lt_iff₀ hη).1 hN
  let q (i : ℕ) : ℚ := 1 + i * ((R - 1) / N)
  let Q (i : ℕ) : ℝ := q i
  have hQ (i : ℕ) : Q i = 1 + i * (((R : ℝ) - 1) / N) := by
    simp [Q, q]
  have hq_mon : StrictMono q := by
    intro i j hij
    have hij' : (i : ℚ) < (j : ℚ) := by exact_mod_cast hij
    exact add_lt_add_right
      (mul_lt_mul_of_pos_right hij' (div_pos (sub_pos.mpr hR) hNrat)) 1
  have hQ_mon : StrictMono Q := by
    intro i j hij
    change ((q i : ℚ) : ℝ) < (q j : ℝ)
    exact_mod_cast hq_mon hij
  have hQ0 : Q 0 = 1 := by simp [hQ]
  have hQN : Q N = (R : ℝ) := by
    rw [hQ]
    field_simp
    ring
  have hq0 : q 0 = 1 := by simp [q]
  let F (i : ℕ) := f (Q i) + δ
  let W := ∑ i ∈ Finset.range N, F i
  let σ := ε / (2 * (W + 1))
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => add_nonneg (hf0 _) hδ.le
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hUpperCell : ∀ᶠ T in atTop, ∀ i ∈ Finset.range N,
      (μ T).real (Ico (Q i) (Q (i + 1))) ≤ ν.real (Ico (Q i) (Q (i + 1))) + σ := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have h1 : 1 ≤ q i := hq0 ▸ hq_mon.monotone (Nat.zero_le i)
    filter_upwards [hupper (q i) (q (i + 1)) h1 (hq_mon (Nat.lt_succ_self _)) σ hσ]
      with T hT
    exact (measureReal_mono Ico_subset_Icc_self).trans hT
  have hClose {i x} (hi : i ∈ Finset.range N) (hx : x ∈ Ico (Q i) (Q (i + 1))) :
      |f x - f (Q i)| < δ := by
    have hiN := Finset.mem_range.mp hi
    have hu : Q (i + 1) ≤ (R : ℝ) := by
      rw [← hQN]
      exact hQ_mon.monotone (Nat.succ_le_of_lt hiN)
    have h1 : 1 ≤ Q i := hQ0 ▸ hQ_mon.monotone (Nat.zero_le i)
    have hxC : x ∈ Icc 1 (R : ℝ) := ⟨h1.trans hx.1, hx.2.le.trans hu⟩
    have hiC : Q i ∈ Icc 1 (R : ℝ) := ⟨h1, hx.1.trans hxC.2⟩
    have hdist : dist x (Q i) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hdiff : Q (i + 1) - Q i = ((R : ℝ) - 1) / N := by
        simp only [hQ, Nat.cast_add, Nat.cast_one]
        ring
      exact ((sub_lt_sub_right hx.2 _).trans_eq hdiff).trans hwidth
    simpa [Real.dist_eq] using hunif x hxC (Q i) hiC hdist
  filter_upwards [hUpperCell] with T hT
  have hfTop {a b : ℝ} : ν (Ico a b) ≠ ∞ :=
    measure_ne_top_of_subset Ico_subset_Icc_self isCompact_Icc.measure_lt_top.ne
  have hcell (i : ℕ) (hi : i ∈ Finset.range N) :
      (∫ x in Ico (Q i) (Q (i + 1)), f x ∂μ T) ≤
        (∫ x in Ico (Q i) (Q (i + 1)), f x ∂ν) +
          2 * δ * ν.real (Ico (Q i) (Q (i + 1))) + σ * F i := by
    let S := Ico (Q i) (Q (i + 1))
    have hμle : (∫ x in S, f x ∂μ T) ≤ (μ T).real S * F i := by
      rw [← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on (hfμ T).integrableOn
        (integrableOn_const (measure_ne_top _ _)) measurableSet_Ico
      intro x hx
      dsimp [F]
      linarith [(abs_lt.mp (hClose hi hx)).2]
    have hνle : ν.real S * (f (Q i) - δ) ≤ ∫ x in S, f x ∂ν := by
      rw [← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on (integrableOn_const hfTop) hfν.integrableOn measurableSet_Ico
      intro x hx
      linarith [(abs_lt.mp (hClose hi hx)).1]
    have hfip : 0 ≤ F i := add_nonneg (hf0 _) hδ.le
    have hmul := mul_le_mul_of_nonneg_right (hT i hi) hfip
    change (∫ x in S, f x ∂μ T) ≤ (∫ x in S, f x ∂ν) + 2 * δ * ν.real S + σ * F i
    dsimp [F] at *
    linarith [show (ν.real S + σ) * (f (Q i) + δ) =
      (ν.real S * (f (Q i) - δ)) + 2 * δ * ν.real S + σ * (f (Q i) + δ) by ring]
  have hνsum : (∑ i ∈ Finset.range N, ν.real (Ico (Q i) (Q (i + 1)))) = V := by
    have h := integral_split_grid (ρ := ν) (f := fun _ => (1 : ℝ)) hQ_mon.monotone
      (fun _ _ => integrableOn_const hfTop) N
    simpa [V, setIntegral_const, hQ0, hQN] using h.symm
  have h := Finset.sum_le_sum hcell
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [← integral_split_grid hQ_mon.monotone (fun _ _ => (hfμ T).integrableOn),
    ← integral_split_grid hQ_mon.monotone (fun _ _ => hfν.integrableOn),
    hQ0, hQN, hνsum] at h
  change _ ≤ _ + 2 * δ * V + σ * W at h
  have hδV : 2 * δ * V ≤ ε / 2 := by
    have hv : V / (V + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc
      2 * δ * V = (ε / 2) * (V / (V + 1)) := by dsimp [δ]; field_simp; ring
      _ ≤ ε / 2 := by simpa using mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ε / 2)
  have hσW : σ * W ≤ ε / 2 := by
    have hv : W / (W + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc
      σ * W = (ε / 2) * (W / (W + 1)) := by dsimp [σ]; field_simp
      _ ≤ ε / 2 := by simpa using mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ε / 2)
  linarith

/-- The closed-interval upper bound gives a one-sided estimate for every
nonnegative test dominated by a moment probe. The next moment bounds the
part beyond the rational partition. -/
theorem exterior_upper_of_closed_intervals
    {μ : ℝ → Measure ℝ} {ν : Measure ℝ} {p : ℝ → ℝ}
    [∀ T, IsFiniteMeasure (μ T)] [IsLocallyFiniteMeasure ν]
    (hνpoint : ∀ x ≥ 1, ν.real {x} = 0)
    (hμint : ∀ T n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) (μ T))
    (hνint : ∀ n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ν)
    (hmoment : ∀ n, Tendsto (fun T => ∫ x, (x ^ (2 * n) * p x) ∂μ T) atTop
      (𝓝 (∫ x, (x ^ (2 * n) * p x) ∂ν)))
    (hupper : ∀ a b : ℚ, 1 ≤ a → a < b →
      ∀ ε > 0, ∀ᶠ T in atTop, (μ T).real (Icc (a : ℝ) (b : ℝ)) ≤
        ν.real (Icc (a : ℝ) (b : ℝ)) + ε)
    (hp0 : ∀ x, 0 ≤ p x)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfp : ∃ (C : ℝ) (n : ℕ), ∀ x, f x ≤ C * (x ^ (2 * n) * p x))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, (∫ x in Ici 1, f x ∂μ T) ≤ (∫ x in Ici 1, f x ∂ν) + ε := by
  obtain ⟨C₀, n, hC₀⟩ := hfp
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hfC (x : ℝ) : f x ≤ C * (x ^ (2 * n) * p x) :=
    (hC₀ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (probe_nonneg hp0 n x))
  have hfi (ρ : Measure ℝ) (hρ : Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ρ) : Integrable f ρ := by
    refine (hρ.const_mul C).mono' hf.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simpa [Real.norm_of_nonneg (hf0 x)] using hfC x
  let B := (∫ x, (x ^ (2 * (n + 1)) * p x) ∂ν) + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [integral_nonneg (f := (fun x : ℝ => x ^ (2 * (n + 1)) * p x)) (μ := ν) (probe_nonneg hp0 (n + 1))]
  have hEvB : ∀ᶠ T in atTop, (∫ x, (x ^ (2 * (n + 1)) * p x) ∂μ T) ≤ B := by
    have hlt : (∫ x, (x ^ (2 * (n + 1)) * p x) ∂ν) < B := by dsimp [B]; linarith
    exact (tendsto_order.mp (hmoment (n + 1))).2 B hlt |>.mono fun _ ht => ht.le
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * C * B / ε))
  let R : ℚ := N
  have hR1 : (1 : ℝ) < R := (le_max_left _ _).trans_lt (by exact_mod_cast hN)
  have hR : (1 : ℚ) < R := by exact_mod_cast hR1
  have hRp : 0 < (R : ℝ) := by linarith
  have hRB : 2 * C * B / ε < (R : ℝ) := (le_max_right _ _).trans_lt (by exact_mod_cast hN)
  have hBa : C / (R : ℝ) ^ 2 * B ≤ ε / 2 := by
    have h₁ : 2 * C * B < (R : ℝ) * ε := (div_lt_iff₀ hε).1 hRB
    have h₂ : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hε.le
    have h₄ : C * B ≤ ε / 2 * (R : ℝ) ^ 2 := by linarith
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).2 h₄
  have hupper' (a b : ℚ) (ha : 1 ≤ a) (hab : a < b) (e : ℝ) (he : 0 < e) :
      ∀ᶠ T in atTop, (μ T).real (Icc (a : ℝ) (b : ℝ)) ≤
        ν.real (Ico (a : ℝ) (b : ℝ)) + e := by
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast ha.trans hab.le
    have hEq : Ico (a : ℝ) (b : ℝ) = Icc (a : ℝ) (b : ℝ) \ {(b : ℝ)} := by
      ext x
      simp only [mem_Ico, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨⟨hx, hy.le⟩, hy.ne⟩
      · rintro ⟨⟨hx, hy⟩, hn⟩
        exact ⟨hx, lt_of_le_of_ne hy hn⟩
    rw [hEq, measureReal_sdiff_null (hνpoint _ hb) (isCompact_singleton.measure_lt_top.ne)]
    exact hupper a b ha hab e he
  have hComp := compact_Ico_test_upper hupper' hf hf0
    (fun T => hfi _ (hμint T n)) (hfi _ (hνint n)) hR
    (show 0 < ε / 2 by positivity)
  have hTail (T : ℝ) : (∫ x in Ici (R : ℝ), f x ∂μ T) ≤
      C / (R : ℝ) ^ 2 * ∫ x, (x ^ (2 * (n + 1)) * p x) ∂μ T := by
    let c : ℝ := C / (R : ℝ) ^ 2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
    refine integral_mono ((hfi _ (hμint T n)).indicator measurableSet_Ici)
      ((hμint T (n + 1)).const_mul c) ?_
    intro x
    by_cases hx : x ∈ Ici (R : ℝ)
    · rw [indicator_of_mem hx]
      have hpow : (R : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hRp.le hx 2
      refine (hfC x).trans ?_
      change C * (x ^ (2 * n) * p x) ≤ (C / (R : ℝ) ^ 2) * (x ^ (2 * (n + 1)) * p x)
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      have htmp := mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg (hRp.le.trans hx) (2 * n)) (hp0 x))
      calc
        _ = c * ((x ^ (2 * n) * p x) * (R : ℝ) ^ 2) := by
          dsimp [c]
          field_simp
        _ ≤ c * ((x ^ (2 * n) * p x) * x ^ 2) := mul_le_mul_of_nonneg_left htmp hc
        _ = _ := by dsimp [c]; ring
    · rw [indicator_of_notMem hx]
      exact mul_nonneg hc (probe_nonneg hp0 _ _)
  filter_upwards [hComp, hEvB] with T hCT hBT
  rw [← Ico_union_Ici_eq_Ici hR1.le,
    setIntegral_union (by
      exact Set.disjoint_left.2 fun x hx hy => hx.2.not_ge hy)
      measurableSet_Ici (hfi _ (hμint T n)).integrableOn (hfi _ (hμint T n)).integrableOn,
    setIntegral_union (by
      exact Set.disjoint_left.2 fun x hx hy => hx.2.not_ge hy)
      measurableSet_Ici (hfi _ (hνint n)).integrableOn (hfi _ (hνint n)).integrableOn]
  have hcB := (mul_le_mul_of_nonneg_left hBT (by positivity : 0 ≤ C / (R : ℝ) ^ 2)).trans hBa
  have hTailμ := (hTail T).trans hcB
  have hTailν : 0 ≤ ∫ x in Ici (R : ℝ), f x ∂ν := integral_nonneg hf0
  linarith

private theorem interval_test {a b c d : ℝ} (hac : a < c) (hdb : d < b) :
    ∃ f : C(ℝ, ℝ), EqOn f 0 (Ioo a b)ᶜ ∧ EqOn f 1 (Icc c d) ∧
      ∀ x, f x ∈ Icc 0 1 := by
  refine exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl isClosed_Icc ?_
  refine Set.disjoint_left.2 fun x hx hy => hx ?_
  exact ⟨hac.trans_le hy.1, hy.2.trans_lt hdb⟩

private theorem compact_probe_bound {p : ℝ → ℝ} (hp : Continuous p)
    (hp_pos : ∀ x, 0 < p x) {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hvanish : EqOn f 0 (Ioo a b)ᶜ) (hbound : ∀ x, f x ≤ 1) :
    ∃ A > 0, ∀ x, f x ≤ A * p x := by
  obtain ⟨y, hy, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hp.continuousOn
  refine ⟨(p y)⁻¹, inv_pos.mpr (hp_pos y), ?_⟩
  intro x
  by_cases hx : x ∈ Ioo a b
  · calc
      f x ≤ 1 := hbound x
      _ = (p y)⁻¹ * p y := (inv_mul_cancel₀ (hp_pos y).ne').symm
      _ ≤ (p y)⁻¹ * p x :=
        mul_le_mul_of_nonneg_left (hmin (Ioo_subset_Icc_self hx)) (inv_nonneg.mpr (hp_pos y).le)
  · rw [hvanish hx]
    exact mul_nonneg (inv_nonneg.mpr (hp_pos y).le) (hp_pos x).le

private theorem comparison_of_integrable_indicator {ρ : Measure ℝ} {s : Set ℝ}
    (hsm : MeasurableSet s) (hsfin : ρ s ≠ ∞)
    {f : ℝ → ℝ} (hf : Integrable f ρ) (hle : s.indicator (fun _ => (1 : ℝ)) ≤ f) :
    ρ.real s ≤ ∫ x, f x ∂ρ := by
  suffices ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂ρ ≤ ∫ x, f x ∂ρ by
    simpa only [integral_indicator_const _ hsm, smul_eq_mul, mul_one] using this
  exact integral_mono ((integrableOn_const (C := (1 : ℝ)) hsfin).integrable_indicator hsm) hf hle

private theorem comparison_to_integrable_indicator {ρ : Measure ℝ} {s : Set ℝ}
    (hsm : MeasurableSet s) (hsfin : ρ s ≠ ∞)
    {f : ℝ → ℝ} (hf : Integrable f ρ) (hle : f ≤ s.indicator (fun _ => (1 : ℝ))) :
    (∫ x, f x ∂ρ) ≤ ρ.real s := by
  suffices (∫ x, f x ∂ρ) ≤ ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂ρ by
    simpa only [integral_indicator_const _ hsm, smul_eq_mul, mul_one] using this
  exact integral_mono hf ((integrableOn_const (C := (1 : ℝ)) hsfin).integrable_indicator hsm) hle

/-- One-sided bounds at the left endpoint are enough. For the lower bound
one can place both support endpoints strictly inside the requested interval. -/
theorem closed_interval_tendsto
    {μ : ℝ → Measure ℝ} {ν : Measure ℝ} {p : ℝ → ℝ}
    [∀ T, IsFiniteMeasure (μ T)] [IsLocallyFiniteMeasure ν]
    (hμ : ∀ T, ∀ᵐ x ∂μ T, 0 ≤ x)
    (hp : Continuous p) (hp_pos : ∀ x, 0 < p x)
    (hμint : ∀ T n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) (μ T))
    (hνint : ∀ n, Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ν)
    (hmoment : ∀ n, Tendsto (fun T => ∫ x, (x ^ (2 * n) * p x) ∂μ T) atTop
      (𝓝 (∫ x, (x ^ (2 * n) * p x) ∂ν)))
    (hupper : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∃ (C : ℝ) (n : ℕ), ∀ x, f x ≤ C * (x ^ (2 * n) * p x)) →
      ∀ ε > 0, ∀ᶠ T in atTop, (∫ x in Ici 1, f x ∂μ T) ≤
        (∫ x in Ici 1, f x ∂ν) + ε)
    (hν : ∀ {l a b u : ℝ}, 1 ≤ l → l ≤ a → a ≤ b → b ≤ u →
      ν.real (Icc l u) ≤ ν.real (Icc a b) + (a - l) + (u - b))
    {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    Tendsto (fun T => (μ T).real (Icc a b)) atTop (𝓝 (ν.real (Icc a b))) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    let δ := min ((ν.real (Icc a b) - x) / 8) ((b - a) / 8)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδle : δ ≤ (b - a) / 8 := min_le_right _ _
    have hxc : x < ν.real (Icc (a + 2 * δ) (b - 2 * δ)) := by
      have h := hν ha (show a ≤ a + 2 * δ by linarith)
        (show a + 2 * δ ≤ b - 2 * δ by linarith) (show b - 2 * δ ≤ b by linarith)
      have hδx : δ ≤ (ν.real (Icc a b) - x) / 8 := min_le_left _ _
      linarith
    obtain ⟨f, hfzero, hfone, hf01⟩ :=
      interval_test (show a + δ < a + 2 * δ by linarith)
        (show b - 2 * δ < b - δ by linarith)
    obtain ⟨A, hA, hfbound⟩ := compact_probe_bound hp hp_pos
      (show a + δ ≤ b - δ by linarith) hfzero (fun y => (hf01 y).2)
    have hfintν : Integrable f ν := by
      refine ((hνint 0).const_mul A).mono' f.continuous.aestronglyMeasurable ?_
      exact Eventually.of_forall fun y => by
        simpa [Real.norm_of_nonneg (hf01 y).1] using hfbound y
    have hfintμ (T : ℝ) : Integrable f (μ T) := by
      refine ((hμint T 0).const_mul A).mono' f.continuous.aestronglyMeasurable ?_
      exact Eventually.of_forall fun y => by
        simpa [Real.norm_of_nonneg (hf01 y).1] using hfbound y
    have hm : ν.real (Icc (a + 2 * δ) (b - 2 * δ)) ≤ ∫ y, f y ∂ν :=
      comparison_of_integrable_indicator measurableSet_Icc isCompact_Icc.measure_lt_top.ne hfintν
        (fun y => by
          by_cases hy : y ∈ Icc (a + 2 * δ) (b - 2 * δ)
          · rw [indicator_of_mem hy, hfone hy]
            rfl
          · simpa [hy] using (hf01 y).1)
    have ht := exterior_test_tendsto hμ hp (fun y => (hp_pos y).le)
      hμint hνint hmoment hupper f.continuous (fun y => (hf01 y).1)
      (show 1 < a + δ by linarith) hA
      (fun y hy => hfzero (show y ∉ Ioo (a + δ) (b - δ) from fun h => (not_lt_of_ge hy.le) h.1))
      hfbound
    filter_upwards [(tendsto_order.mp ht).1 x (hxc.trans_le hm)] with T hT
    apply hT.trans_le
    refine comparison_to_integrable_indicator measurableSet_Icc (measure_ne_top _ _) (hfintμ T) ?_
    intro y
    by_cases hy : y ∈ Icc a b
    · simpa [hy] using (hf01 y).2
    · have hy' : y ∉ Ioo (a + δ) (b - δ) := fun h =>
        hy ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hy, hfzero hy']
  · intro x hx
    let δ := (x - ν.real (Icc a b)) / 8
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨f, hfzero, hfone, hf01⟩ :=
      interval_test (show a - δ < a by linarith) (show b < b + δ by linarith)
    obtain ⟨A, hA, hfbound⟩ := compact_probe_bound hp hp_pos
      (show a - δ ≤ b + δ by linarith) hfzero (fun y => (hf01 y).2)
    let l := max 1 (a - δ)
    have hla : l ≤ a := max_le ha (by linarith)
    have hl1 : 1 ≤ l := le_max_left _ _
    have hmodel : (∫ y in Ici 1, f y ∂ν) ≤ ν.real (Icc l (b + δ)) := by
      rw [← integral_indicator measurableSet_Ici]
      have hm : Integrable f ν := by
        refine ((hνint 0).const_mul A).mono' f.continuous.aestronglyMeasurable ?_
        exact Eventually.of_forall fun y => by
          simpa [Real.norm_of_nonneg (hf01 y).1] using hfbound y
      refine comparison_to_integrable_indicator measurableSet_Icc isCompact_Icc.measure_lt_top.ne
        (hm.indicator measurableSet_Ici) ?_
      intro y
      by_cases hy : y ∈ Ici (1 : ℝ)
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ Ioo (a - δ) (b + δ)
        · have hI : y ∈ Icc l (b + δ) := ⟨max_le hy hz.1.le, hz.2.le⟩
          simpa [hI] using (hf01 y).2
        · rw [hfzero hz]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_notMem hy]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    filter_upwards [hupper f f.continuous (fun y => (hf01 y).1)
      ⟨A, 0, by simpa using hfbound⟩ δ hδ] with T hT
    have hμcmp : (μ T).real (Icc a b) ≤ ∫ y in Ici 1, f y ∂μ T := by
      rw [← integral_indicator measurableSet_Ici]
      have hm : Integrable f (μ T) := by
        refine ((hμint T 0).const_mul A).mono' f.continuous.aestronglyMeasurable ?_
        exact Eventually.of_forall fun y => by
          simpa [Real.norm_of_nonneg (hf01 y).1] using hfbound y
      refine comparison_of_integrable_indicator measurableSet_Icc (measure_ne_top _ _)
        (hm.indicator measurableSet_Ici) ?_
      intro y
      by_cases hy : y ∈ Icc a b
      · have hy' : y ∈ Ici (1 : ℝ) := ha.trans hy.1
        rw [indicator_of_mem hy, indicator_of_mem hy', hfone hy]
        rfl
      · rw [indicator_of_notMem hy]
        exact indicator_nonneg (fun y _ => (hf01 y).1) _
    have hu : b ≤ b + δ := by linarith
    have hbnd := hν hl1 hla hab.le hu
    have hlower : a - δ ≤ l := le_max_right _ _
    dsimp [δ] at *
    linarith

/-- Montgomery's classical Fourier band supplies these even polynomial tests
when the probe is positive and has sufficiently small compact Fourier support. -/
def H1 : Prop := RiemannHypothesis →
  let μ := fun T : ℝ => ∑ γ ∈ (finite_ordinate_support T).toFinset,
    ∑ η ∈ (finite_ordinate_support T).toFinset,
      ENNReal.ofReal (((zetaCriticalZeroMultiplicity γ : ℝ) *
        zetaCriticalZeroMultiplicity η) / ((T / (2 * Real.pi)) * Real.log T) / 2) •
      Measure.dirac |(η - γ) / (2 * Real.pi / Real.log T)|
  let ν := ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
    (volume.restrict (Ici (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (guePairKernel u))
  ∃ p : ℝ → ℝ, Continuous p ∧ (∀ u, 0 < p u) ∧ ∀ n : ℕ,
    Integrable (fun u => u ^ (2 * n) * p u) ν ∧
      Tendsto (fun T : ℝ => ∫ u, u ^ (2 * n) * p u ∂μ T) atTop
        (𝓝 (∫ u, u ^ (2 * n) * p u ∂ν))

/-- A one-sided estimate for the positive ordered pairs at spacings at least one. -/
def H2 : Prop := RiemannHypothesis →
  ∀ a b : ℚ, 1 ≤ a → a < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop,
      (zetaPairCorrelationCount T (a : ℝ) (b : ℝ) : ℝ) /
          ((T / (2 * Real.pi)) * Real.log T) ≤
        (∫ u in (a : ℝ)..(b : ℝ), guePairKernel u) + ε

theorem main : H1 → H2 →
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H2 := by
  intro hMoments hEnclosure hRH a b hab₁ hab
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast hab₁
  have hb : (a : ℝ) < b := by exact_mod_cast hab
  let μ (T : ℝ) : Measure ℝ := (∑ x ∈ (finite_ordinate_support T).toFinset,
     ∑ y ∈ (finite_ordinate_support T).toFinset,
        ENNReal.ofReal ((((zetaCriticalZeroMultiplicity x : ℝ) *
          zetaCriticalZeroMultiplicity y) / ((T / (2 * Real.pi)) * Real.log T)) / 2) •
          Measure.dirac |(y - x) / (2 * Real.pi / Real.log T)|)
  let ν : Measure ℝ := (((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) +
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun x => ENNReal.ofReal (guePairKernel x)))
  have : ∀ T : ℝ, IsFiniteMeasure (μ T) := pairMass_finite
  have : IsLocallyFiniteMeasure ν := modelMass_locallyFinite
  obtain ⟨p, hp, hp_pos, hp_moments⟩ := hMoments hRH
  have hνint (n : ℕ) : Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) ν := (hp_moments n).1
  have hμint (T : ℝ) (n : ℕ) : Integrable ((fun x : ℝ => x ^ (2 * n) * p x)) (μ T) :=
    pairMass_integrable T ((fun x : ℝ => x ^ (2 * n) * p x))
  have hlim (n : ℕ) : Tendsto (fun T => ∫ x, (x ^ (2 * n) * p x) ∂μ T) atTop
      (𝓝 (∫ x, (x ^ (2 * n) * p x) ∂ν)) := (hp_moments n).2
  have hupper (l u : ℚ) (hl : 1 ≤ l) (hlu : l < u) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T in atTop, (μ T).real (Icc (l : ℝ) (u : ℝ)) ≤
        ν.real (Icc (l : ℝ) (u : ℝ)) + ε := by
    have hl' : 0 < (l : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hl)
    have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu.le
    filter_upwards [eventually_gt_atTop (1 : ℝ), hEnclosure hRH l u hl hlu ε hε] with T hT h
    simpa only [μ, ν, pairMass_closed_eq hT hl', modelMass_closed_eq hl' hlu'] using h
  have hu := exterior_upper_of_closed_intervals modelMass_singleton
    hμint hνint hlim hupper (fun x => (hp_pos x).le)
  have ht := closed_interval_tendsto pairMass_nonneg_support hp hp_pos hμint hνint hlim
    hu (fun hl hla hab hbu => modelMass_shell hl hla hab hbu) ha hb
  rw [modelMass_closed_eq (zero_lt_one.trans_le ha) hb.le] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact pairMass_closed_eq hT (zero_lt_one.trans_le ha)

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1
