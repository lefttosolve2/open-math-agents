import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1
import Mathlib

/-!
# Summability of (j + 1)^2 exp(-c j^ε)

Step H2 of reduction R60.H1.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for c, ε > 0 the
series Σ_j (j + 1)^2 exp(-c j^ε) converges. Elementary.

Proof. log j = o(j^ε) (Mathlib's isLittleO_log_rpow_atTop), so eventually 4 log j ≤ c j^ε, that is
exp(-c j^ε) ≤ j^(-4); with (j + 1)^2 ≤ 4 j^2 the terms are eventually at most 4 / j^2, which is
summable.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1.H2 := by
  intro c ε hc hε
  have hlo := (isLittleO_log_rpow_atTop hε).bound (show (0 : ℝ) < c / 8 by positivity)
  have hev : ∀ᶠ j : ℕ in Filter.atTop, ‖Real.log (j : ℝ)‖ ≤ c / 8 * ‖(j : ℝ) ^ ε‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  have hs : Summable (fun j : ℕ => 4 * (((j : ℝ)) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with j hj h1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos hj1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hlogj : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg hj1
  have hr : 0 ≤ (j : ℝ) ^ ε := Real.rpow_nonneg hj0.le ε
  rw [Real.norm_of_nonneg hlogj, Real.norm_of_nonneg hr] at hj
  have e4 : Real.log ((j : ℝ) ^ 4) = 4 * Real.log (j : ℝ) := by
    rw [Real.log_pow]; norm_num
  have e3 : (((j : ℝ)) ^ 4)⁻¹ = Real.exp (-(4 * Real.log (j : ℝ))) := by
    rw [← e4, Real.exp_neg, Real.exp_log (by positivity)]
  have hexp : Real.exp (-c * (j : ℝ) ^ ε) ≤ (((j : ℝ)) ^ 4)⁻¹ := by
    rw [e3]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le hr]
  have hsq : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
  calc ((j : ℝ) + 1) ^ 2 * Real.exp (-c * (j : ℝ) ^ ε)
      ≤ (4 * (j : ℝ) ^ 2) * (((j : ℝ)) ^ 4)⁻¹ :=
        mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
    _ = 4 * (((j : ℝ)) ^ 2)⁻¹ := by field_simp
