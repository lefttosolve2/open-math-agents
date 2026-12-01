import OMAReductions.R_Erdos359_erdos_359_parts_ii_R2
import Mathlib

open Filter Asymptotics Topology

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R2.H1 := by
  intro h A hA c hc
  have hrpow : Tendsto (fun k : ℕ => Real.log k / (k : ℝ) ^ c) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun k : ℕ => Real.log (Real.log k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun k : ℕ => (k * Real.log k / Real.log (Real.log k)) / (k : ℝ) ^ (1 + c))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow ?_ ?_
    · filter_upwards [hll.eventually_ge_atTop 1, eventually_ge_atTop 1] with k hM hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hL := Real.log_natCast_nonneg k
      exact div_nonneg (div_nonneg (mul_nonneg hk0.le hL) (by linarith))
        (Real.rpow_nonneg hk0.le _)
    · filter_upwards [hll.eventually_ge_atTop 1, eventually_ge_atTop 1] with k hM hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hL := Real.log_natCast_nonneg k
      have hP : 0 < (k : ℝ) ^ c := Real.rpow_pos_of_pos hk0 c
      have hM0 : Real.log (Real.log k) ≠ 0 := by linarith
      have hp : (k : ℝ) ^ (1 + c) = k * (k : ℝ) ^ c := by
        rw [Real.rpow_add hk0, Real.rpow_one]
      have heq : (k * Real.log k / Real.log (Real.log k)) / (k : ℝ) ^ (1 + c) =
          Real.log k / (k : ℝ) ^ c / Real.log (Real.log k) := by
        rw [hp]
        field_simp <;> ring
      rw [heq]
      exact div_le_self (div_nonneg hL hP.le) hM
  have hequiv := (h A hA).div
    (IsEquivalent.refl : (fun k : ℕ => (k : ℝ) ^ (1 + c)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ (1 + c)))
  exact hequiv.symm.tendsto_nhds hg
