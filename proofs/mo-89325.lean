import OMAStatements.S_mo_89325
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic

-- Problem: Gaussian type integral with inverse square root (MathOverflow 89325)
-- Credit: @yhay81
-- |integrand 0 b x| = exp(-x²/2)/|x| ≥ 1/(2|x|) for |x| ≤ 1, so x⁻¹ = O(integrand) near 0.

open OMA.S_mo_89325 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b h
  have hI : IntervalIntegrable (integrand 0 b) MeasureTheory.volume (-1) 1 :=
    h.intervalIntegrable
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 0) ?_ (by norm_num)
    (by rw [Set.mem_uIcc]; left; constructor <;> norm_num) hI
  refine Asymptotics.IsBigO.of_bound 2 ?_
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [this] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    exact hx.le
  filter_upwards [hev] with x hx
  have hn : ‖integrand 0 b x‖ = |x|⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [integrand, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-(x : ℂ) ^ 2 / 2 + Complex.I * x * b).re = -x ^ 2 / 2 := by
      simp [Complex.add_re, Complex.mul_re, sq]
    rw [hre]
    congr 1
    rw [abs_inv, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_abs]
  rw [hn, sub_zero, Real.norm_eq_abs, abs_inv]
  have he : 1 / 2 ≤ Real.exp (-x ^ 2 / 2) := by
    have := Real.add_one_le_exp (-x ^ 2 / 2)
    have : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    linarith
  have hx0 : 0 ≤ |x|⁻¹ := inv_nonneg.2 (abs_nonneg x)
  nlinarith
