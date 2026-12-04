import OMAStatements.S_mo_259569
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Real Filter Finset
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  let θ (n : ℕ) : ℝ := π / (2 : ℝ)^n
  let a (n : ℕ) : ℝ := (2 : ℝ)^n * sin (θ n)
  have θpos (n : ℕ) : 0 < θ n := div_pos pi_pos (by positivity)
  have θle (n : ℕ) : θ n ≤ π :=
    div_le_self pi_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have θstep (n : ℕ) : θ n = 2 * θ (n+1) := by
    dsimp [θ]
    rw [pow_succ]
    field_simp
  have hdiff (n : ℕ) :
      (2 : ℝ)^(n+1) * sin (θ (n+1)) * (1-cos (θ (n+1))) = a (n+1) - a n := by
    dsimp only [a]
    rw [θstep n, sin_two_mul, pow_succ (2 : ℝ) n]
    ring
  have hnonneg (n : ℕ) :
      0 ≤ (2 : ℝ)^(n+1) * sin (θ (n+1)) * (1-cos (θ (n+1))) :=
    mul_nonneg (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (θpos _).le (θle _)))
      (sub_nonneg.mpr (cos_le_one _))
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg π).2
  have hsum (n : ℕ) :
      ∑ k ∈ range n, (2 : ℝ)^(k+1) * sin (θ (k+1)) * (1-cos (θ (k+1))) = a n := by
    induction n with
    | zero => simp [a, θ]
    | succ n ih => rw [sum_range_succ, ih, hdiff]; ring
  simp only [hsum]
  have hθ : Tendsto θ atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
          (r := (2 : ℝ)⁻¹) (by norm_num)
      simpa only [θ, inv_pow, div_eq_mul_inv, mul_zero] using hp.const_mul π
    · exact Eventually.of_forall fun n => by simpa using (θpos n).ne'
  have hsin : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    convert (hasDerivAt_sin 0).tendsto_slope using 1
    · ext t
      simp [slope, div_eq_inv_mul]
    · simp
  have hlim := (hsin.comp hθ).const_mul π
  convert hlim using 1
  · ext n
    dsimp [a, θ, Function.comp_def]
    have hpow : (2 : ℝ)^n ≠ 0 := by positivity
    field_simp
  · ring
