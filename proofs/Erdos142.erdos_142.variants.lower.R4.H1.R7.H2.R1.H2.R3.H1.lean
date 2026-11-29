import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R3.H1
-/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R3.H1 := by
  intro C c A hC hc hA
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_atTop : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hrpow_atTop : Tendsto (fun u : ℝ => u ^ (A - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hratio_atTop : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ (A - 1)) atTop atTop :=
    hrpow_atTop.comp hll_atTop
  have hM : ∃ M : ℝ, 0 < M ∧ Real.log C + 3 * M ≤ c * M * (6 / c) := by
    refine ⟨max 1 ((Real.log C + 1) / 3), by positivity, ?_⟩
    have h1 : 1 ≤ max 1 ((Real.log C + 1) / 3) := le_max_left _ _
    have h2 : (Real.log C + 1) / 3 ≤ max 1 ((Real.log C + 1) / 3) := le_max_right _ _
    have hsimp : c * max 1 ((Real.log C + 1) / 3) * (6 / c) = 6 * max 1 ((Real.log C + 1) / 3) := by
      field_simp [hc.ne']
    rw [hsimp]
    linarith
  obtain ⟨M, hMpos, hMineq⟩ := hM
  filter_upwards [hlog_atTop.eventually_gt_atTop 1,
    hll_atTop.eventually_ge_atTop M,
    hratio_atTop.eventually_ge_atTop (6 / c)] with n hlog1 hllM hrat
  set L := Real.log (n : ℝ)
  set u := Real.log L
  have hLpos : 0 < L := by linarith
  have hupos : 0 < u := lt_of_lt_of_le hMpos hllM
  have huA : u ^ A = u * u ^ (A - 1) := by
    rw [← Real.rpow_one_add' hupos.le (by linarith)]
    congr 1; ring
  have hcuA : c * u ^ A ≥ 6 * u := by
    rw [huA]
    have h1 : c * (u * (6 / c)) ≤ c * (u * u ^ (A - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat hupos.le) hc.le
    have h2 : c * (u * (6 / c)) = 6 * u := by field_simp [hc.ne']
    linarith
  have h3u : Real.log C + 3 * u ≤ c * u ^ A := by
    have hsimp : c * M * (6 / c) = 6 * M := by field_simp [hc.ne']
    rw [hsimp] at hMineq
    linarith
  have hexp_bound : C * Real.exp (-c * u ^ A) ≤ Real.exp (-3 * u) := by
    have hCeq : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
    rw [hCeq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hL3 : Real.exp (-3 * u) = 1 / L ^ (3 : ℝ) := by
    rw [show -3 * u = -(3 * Real.log L) by ring, Real.exp_neg, one_div]
    congr 1
    rw [Real.rpow_def_of_pos hLpos, mul_comm]
  rw [← hL3]
  exact hexp_bound
