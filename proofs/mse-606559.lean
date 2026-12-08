import OMAStatements.S_mse_606559
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_606559.main := by
  have gen : ∀ X : ℝ, 1 ≤ X → |(X + 1 / X) * Real.sin (1 / X) - 1| ≤ 1 / X := by
    intro X hX
    have hXp : 0 < X := by linarith
    have he0 : 0 < 1 / X := by positivity
    have he1 : 1 / X ≤ 1 := by
      rw [div_le_one hXp]
      exact hX
    have hXe : X * (1 / X) = 1 := by field_simp
    have hsu : Real.sin (1 / X) ≤ 1 / X := Real.sin_le he0.le
    have hsl : 1 / X - (1 / X) ^ 3 / 6 < Real.sin (1 / X) := Real.sin_gt_sub_cube he0
    generalize 1 / X = e at *
    generalize Real.sin e = s at *
    have hXe3 : X * e ^ 3 = e ^ 2 := by
      rw [show X * e ^ 3 = (X * e) * e ^ 2 by ring, hXe, one_mul]
    have he2 : e ^ 2 ≤ 1 := by nlinarith
    have he4 : e ^ 4 ≤ e ^ 2 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr he2)]
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X + e) (sub_nonneg.mpr hsl.le)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X + e) (sub_nonneg.mpr hsu), mul_nonneg he0.le (sub_nonneg.mpr he1)]
  have hs : ∀ n : ℕ, Real.sin (2 * (n : ℝ) * Real.pi + 1 / (2 * (n : ℝ) * Real.pi)) = Real.sin (1 / (2 * (n : ℝ) * Real.pi)) := by
    intro n
    rw [show 2 * (n : ℝ) * Real.pi + 1 / (2 * (n : ℝ) * Real.pi) = 1 / (2 * (n : ℝ) * Real.pi) + n * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi _ n
  have hXt : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) * Real.pi) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)).congr (fun n => by ring)
  have hin : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) * Real.pi + 1 / (2 * (n : ℝ) * Real.pi)) * Real.sin (2 * (n : ℝ) * Real.pi + 1 / (2 * (n : ℝ) * Real.pi))) Filter.atTop (nhds 1) := by
    have hq : Filter.Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ) * Real.pi)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hXt
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hq
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hX1 : (1 : ℝ) ≤ 2 * (n : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
    rw [Real.norm_eq_abs, hs n]
    exact gen _ hX1
  exact (Real.continuous_sin.tendsto 1).comp hin
