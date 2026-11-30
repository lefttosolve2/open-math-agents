import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2
import Mathlib.Analysis.PSeries

/-!
# Weighted summability comparison with a p-series

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2.H1`:
if `f ≥ 0` is eventually bounded by `C / j ^ (1 + 2 * ε)` with `ε > 0`, then
`fun j => (j : ℝ) ^ ε * f j` is summable by comparison with `max C 0 * (j : ℝ) ^ (-(1 + ε))`.
-/

-- Credit: @matheusjunior

open Filter Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2.H1 := by
  intro f ε C hε hf hev
  have hsum_base : Summable (fun j : ℕ => ((j : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum : Summable (fun j : ℕ => max C 0 * ((j : ℝ) ^ (1 + ε))⁻¹) :=
    hsum_base.mul_left (max C 0)
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with j hj h1
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (j : ℝ) ^ ε := Real.rpow_pos_of_pos hjpos ε
  have hpow1_pos : (0 : ℝ) < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hjpos (1 + ε)
  have hnn : 0 ≤ (j : ℝ) ^ ε * f j := mul_nonneg hpow_pos.le (hf j)
  rw [Real.norm_of_nonneg hnn]
  have hsplit : (j : ℝ) ^ (1 + 2 * ε) = (j : ℝ) ^ (1 + ε) * (j : ℝ) ^ ε := by
    rw [← Real.rpow_add hjpos]
    congr 1
    ring
  calc
    (j : ℝ) ^ ε * f j ≤ (j : ℝ) ^ ε * (C / (j : ℝ) ^ (1 + 2 * ε)) :=
      mul_le_mul_of_nonneg_left hj hpow_pos.le
    _ = C * ((j : ℝ) ^ (1 + ε))⁻¹ := by
      rw [hsplit]
      field_simp [hpow_pos.ne', hpow1_pos.ne']
    _ ≤ max C 0 * ((j : ℝ) ^ (1 + ε))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hpow1_pos.le)
