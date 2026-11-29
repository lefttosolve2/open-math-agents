import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2.H1 := by
  intro C c A hc hA
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA).comp hloglog
  have hhalf : 0 < c / 2 := by linarith
  have hmul : Tendsto (fun N : ℕ => (c / 2) * Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hhalf).mpr hpow
  have hexp : Tendsto (fun N : ℕ =>
      Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ A)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hmul
  filter_upwards [hexp.eventually_ge_atTop C, hlog.eventually_ge_atTop (Real.exp 1),
      Filter.eventually_ge_atTop 3] with N hN hlogN hN3
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hone : (1 : ℝ) < Real.exp 1 := by
    simpa [Real.exp_zero] using Real.exp_strictMono (by norm_num : (0 : ℝ) < 1)
  have hloggt : (1 : ℝ) < Real.log (N : ℝ) := lt_of_lt_of_le hone hlogN
  set L : ℝ := Real.log (Real.log (N : ℝ)) ^ A
  have hsum : -(c / 2) * L - (-c * L) = (c / 2) * L := by ring
  have hdiv : Real.exp (-(c / 2) * L) / Real.exp (-c * L) = Real.exp ((c / 2) * L) := by
    rw [← Real.exp_sub, hsum]
  have step1 : C * Real.exp (-c * L) ≤ Real.exp (-(c / 2) * L) := by
    rw [← le_div_iff₀ (Real.exp_pos _), hdiv]
    exact hN
  calc
    C * (N : ℝ) * Real.exp (-c * L) = (N : ℝ) * (C * Real.exp (-c * L)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * L) := mul_le_mul_of_nonneg_left step1 hN0.le
