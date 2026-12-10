import OMAReductions.R_mo_406489_R1
import Mathlib

/-!
The moment-indeterminate branch of the Gaussian MMSE characterization problem
(Ted Gilbraith, MathOverflow 406489, Gaussian energy reduction by @artnoage,
PR #181242). Moment-determinate laws are handled directly. In particular, one
finite exponential absolute moment suffices: the positive cosh series transfers
exponential integrability across equal moments and the complex MGF identity
theorem recovers the law. For the remaining pairs, the real part of the
characteristic function and pairwise products of its imaginary part on rational
frequencies determine the law up to reflection.
-/

namespace OMA.R_mo_406489_R1_H2_R1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private def AllMoments (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, Integrable (fun x : ℝ => |x| ^ n) μ

private def SameMoments (μ ν : Measure ℝ) : Prop :=
  ∀ n : ℕ, (∫ x : ℝ, x ^ n ∂ν) = ∫ x : ℝ, x ^ n ∂μ

private def MomentDeterminate (μ : Measure ℝ) : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    AllMoments ν → SameMoments μ ν → ν = μ

private def HasExponentialMoment (μ : Measure ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Integrable (fun x : ℝ => Real.exp (r * |x|)) μ

private theorem transferred_cosh {μ ν : Measure ℝ} (hm : AllMoments μ)
    (hn : AllMoments ν) (hs : SameMoments μ ν) (r : ℝ)
    (h : Integrable (fun x : ℝ => Real.cosh (r * x)) μ) :
    Integrable (fun x : ℝ => Real.cosh (r * x)) ν := by
  let coeff (n : ℕ) (x : ℝ) := (r * x) ^ (2 * n) / ((2 * n).factorial : ℝ)
  have hnonneg (n : ℕ) (x : ℝ) : 0 ≤ coeff n x := by
    dsimp [coeff]
    rw [pow_mul]
    positivity
  have hmeas (ρ : Measure ℝ) (n : ℕ) : AEStronglyMeasurable (coeff n) ρ := by
    dsimp [coeff]
    fun_prop
  have hterm (ρ : Measure ℝ) (hρ : AllMoments ρ) (n : ℕ) : Integrable (coeff n) ρ := by
    have hpow : Integrable (fun x : ℝ => x ^ (2 * n)) ρ := by
      simpa only [pow_abs_two_mul] using hρ (2 * n)
    simpa only [coeff, mul_pow, div_eq_mul_inv] using
      (hpow.const_mul (r ^ (2 * n))).mul_const (((2 * n).factorial : ℝ)⁻¹)
  have hseries (ρ : Measure ℝ) :
      (∫⁻ x, ENNReal.ofReal (Real.cosh (r * x)) ∂ρ) =
        ∑' n, ∫⁻ x, ENNReal.ofReal (coeff n x) ∂ρ := by
    calc
      _ = ∫⁻ x, ∑' n, ENNReal.ofReal (coeff n x) ∂ρ := by
        apply lintegral_congr
        intro x
        exact ((Real.hasSum_cosh (r * x)).tsum_eq ▸
          ENNReal.ofReal_tsum_of_nonneg (fun n => hnonneg n x)
            (Real.hasSum_cosh (r * x)).summable)
      _ = _ := lintegral_tsum (fun n => (hmeas ρ n).aemeasurable.ennreal_ofReal)
  have hcoeff (n : ℕ) : (∫ x, coeff n x ∂ν) = ∫ x, coeff n x ∂μ := by
    simp only [coeff, mul_pow, div_eq_mul_inv, integral_mul_const, integral_const_mul, hs (2 * n)]
  have heq : (∫⁻ x, ENNReal.ofReal (Real.cosh (r * x)) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (Real.cosh (r * x)) ∂μ := by
    rw [hseries ν, hseries μ]
    congr 1 with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm ν hn n) (.of_forall (hnonneg n)),
      ← ofReal_integral_eq_lintegral_ofReal (hterm μ hm n) (.of_forall (hnonneg n)), hcoeff]
  have hpos (ρ : Measure ℝ) : 0 ≤ᵐ[ρ] fun x : ℝ => Real.cosh (r * x) :=
    .of_forall fun x => (Real.cosh_pos (r * x)).le
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (hpos ν)).mp
    (heq ▸ (lintegral_ofReal_ne_top_iff_integrable h.1 (hpos μ)).mpr h)

private theorem exp_interval {ρ : Measure ℝ} {r : ℝ} (hr : 0 < r)
    (h : Integrable (fun x : ℝ => Real.cosh (r * x)) ρ) :
    Ioo (-r) r ⊆ interior (integrableExpSet id ρ) := by
  apply isOpen_Ioo.subset_interior_iff.mpr
  intro t ht
  have hbound (x : ℝ) : Real.exp (t * x) ≤ 2 * Real.cosh (r * x) := by
    have ht' : |t| ≤ r := (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    have htx : t * x ≤ r * |x| := by
      calc
        t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right ht' (abs_nonneg x)
    refine (Real.exp_le_exp.mpr htx).trans ?_
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, Real.cosh_eq]
      linarith [Real.exp_pos (-(r * x))]
    · rw [abs_of_nonpos hx, mul_neg, Real.cosh_eq]
      linarith [Real.exp_pos (r * x)]
  change Integrable (fun x : ℝ => Real.exp (t * x)) ρ
  exact (h.const_mul 2).mono' (by fun_prop)
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbound x)

private theorem determinate_of_exponential {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : AllMoments μ) (hExp : HasExponentialMoment μ) : MomentDeterminate μ := by
  intro ν inst hn hs
  obtain ⟨r, hr, hExp⟩ := hExp
  have hμ : Integrable (fun x : ℝ => Real.cosh (r * x)) μ := by
    apply hExp.mono' (by fun_prop)
    refine .of_forall fun x => ?_
    have hp : Real.exp (r * x) ≤ Real.exp (r * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hr.le)
    have hn : Real.exp (-(r * x)) ≤ Real.exp (r * |x|) :=
      Real.exp_le_exp.mpr (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs x) hr.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
    linarith
  have hν := transferred_cosh hm hn hs r hμ
  have hμI := exp_interval hr hμ
  have hνI := exp_interval hr hν
  let S : Set ℂ := {z | z.re ∈ Ioo (-r) r}
  have hS : IsPreconnected S := ((convex_Ioo (-r) r).linear_preimage Complex.reLm).isPreconnected
  have h0 : (0 : ℂ) ∈ S := by simp [S, hr]
  have hμA : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hμI hz)
  have hνA : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hνI hz)
  have hder (n : ℕ) : iteratedDeriv n (complexMGF id ν) 0 =
      iteratedDeriv n (complexMGF id μ) 0 := by
    rw [iteratedDeriv_complexMGF (hνI h0) n, iteratedDeriv_complexMGF (hμI h0) n]
    simp only [zero_mul, Complex.exp_zero, mul_one, id_eq, ← Complex.ofReal_pow,
      integral_complex_ofReal, hs n]
  have hnear : complexMGF id ν =ᶠ[𝓝 (0 : ℂ)] complexMGF id μ := by
    have left := (hνA 0 h0).hasFPowerSeriesAt
    have right := (hμA 0 h0).hasFPowerSeriesAt
    simp only [hder] at left
    filter_upwards [left.eventually_hasSum, right.eventually_hasSum] with z hz hz'
    simpa only [zero_add] using hz.unique hz'
  have heq := hνA.eqOn_of_preconnected_of_eventuallyEq hμA hS h0 hnear
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply heq
  simp [S, hr]

private noncomputable def energy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ z : ℝ, (∫ x : ℝ, x * Real.exp (-(z - x) ^ 2 / (2 * t)) ∂μ) ^ 2 /
    (∫ x : ℝ, Real.exp (-(z - x) ^ 2 / (2 * t)) ∂μ)

private def RemainingPair (μ ν : Measure ℝ) : Prop :=
  AllMoments μ ∧ AllMoments ν ∧ SameMoments μ ν ∧
  ¬ MomentDeterminate μ ∧ ¬ MomentDeterminate ν ∧
  ¬ HasExponentialMoment μ ∧ ¬ HasExponentialMoment ν ∧
  (∫ x : ℝ, x ∂μ) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂μ) = 1 ∧
  (∫ x : ℝ, x ∂ν) = 0 ∧ (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧
  (∀ t : ℝ, 0 < t → energy μ t = energy ν t)

/-- The Gaussian energy and the common moments recover the cosine transform on ℚ. -/
def H1 : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    RemainingPair μ ν → ∀ u : ℚ, (charFun ν (u : ℝ)).re = (charFun μ (u : ℝ)).re

/-- The same data recover reflection-invariant products of sine coefficients on ℚ. -/
def H2 : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    RemainingPair μ ν → ∀ u v : ℚ,
      (charFun ν (u : ℝ)).im * (charFun ν (v : ℝ)).im =
        (charFun μ (u : ℝ)).im * (charFun μ (v : ℝ)).im

private theorem global_sign (f g : ℚ → ℝ) (h : ∀ u v, f u * f v = g u * g v) :
    (∀ u, f u = g u) ∨ (∀ u, f u = -g u) := by
  by_cases hzero : ∀ u, g u = 0
  · left
    intro u
    have hu := h u u
    rw [hzero u, mul_zero] at hu
    simpa [hzero u] using (mul_eq_zero.mp hu).elim id id
  · push Not at hzero
    obtain ⟨a, ha⟩ := hzero
    have hfactor : (f a - g a) * (f a + g a) = 0 := by nlinarith only [h a a]
    rcases mul_eq_zero.mp hfactor with hplus | hminus
    · left
      intro u
      have hu := h a u
      rw [sub_eq_zero.mp hplus] at hu
      exact mul_left_cancel₀ ha hu
    · right
      intro u
      have hu := h a u
      have hs : f a = -g a := by linarith only [hminus]
      rw [hs, neg_mul, ← mul_neg] at hu
      exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ ha hu)

private theorem reflected_charFun (μ : Measure ℝ) (t : ℝ) :
    charFun (μ.map Neg.neg) t = charFun μ (-t) := by
  rw [charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop), charFun_apply_real]
  congr 1
  funext x
  congr 1
  push_cast
  ring

private theorem eq_of_rational_charFun {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : ℚ, charFun μ (u : ℝ) = charFun ν (u : ℝ)) : μ = ν := by
  exact Measure.ext_of_charFun
    (Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun (funext h))

theorem main : H1 → H2 → OMA.R_mo_406489_R1.H2 := by
  intro recoverRe recoverIm μ ν _ _ hm hn hμ0 hμ1 hν0 hν1 hs hE
  by_cases hdμ : MomentDeterminate μ
  · exact Or.inl (hdμ ν hn hs)
  have hsym : SameMoments ν μ := fun n => (hs n).symm
  by_cases hdν : MomentDeterminate ν
  · exact Or.inl (hdν μ hm hsym).symm
  have hneμ : ¬ HasExponentialMoment μ := fun h => hdμ (determinate_of_exponential hm h)
  have hneν : ¬ HasExponentialMoment ν := fun h => hdν (determinate_of_exponential hn h)
  have hdata : RemainingPair μ ν :=
    ⟨hm, hn, hs, hdμ, hdν, hneμ, hneν, hμ0, hμ1, hν0, hν1, hE⟩
  have hre := recoverRe μ ν hdata
  rcases global_sign _ _ (recoverIm μ ν hdata) with him | him
  · left
    apply eq_of_rational_charFun
    intro u
    exact Complex.ext (hre u) (him u)
  · right
    apply eq_of_rational_charFun
    intro u
    rw [reflected_charFun, charFun_neg]
    exact Complex.ext (by simpa using hre u) (by simpa using him u)

end OMA.R_mo_406489_R1_H2_R1
