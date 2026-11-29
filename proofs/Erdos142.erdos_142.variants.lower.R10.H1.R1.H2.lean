import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R10.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R10.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H2
  intro C ε hC hε
  have hL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hL.eventually (Filter.eventually_ge_atTop 1)
  have h2 := hL.eventually ((tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop (5 * C)))
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 2] with N hN1 hN2 hN3 p hp1 hp2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast (by omega : N ≤ p))
  have hp5 : (p : ℝ) ≤ 5 * N := by exact_mod_cast (by omega : p ≤ 5 * N)
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  have hpow1 : L ^ (1 + 2 * ε) ≤ (Real.log p) ^ (1 + 2 * ε) :=
    Real.rpow_le_rpow hL0.le hLp (by linarith)
  have hsplit : L ^ (1 + 2 * ε) = L ^ (1 + ε) * L ^ ε := by
    rw [← Real.rpow_add hL0]; ring_nf
  have hA : 0 < L ^ (1 + ε) := Real.rpow_pos_of_pos hL0 _
  have hlp : 0 < (Real.log p) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos (by linarith) _
  have key : C * p * L ^ (1 + ε) ≤ N * (Real.log p) ^ (1 + 2 * ε) := by
    calc C * p * L ^ (1 + ε) ≤ C * (5 * N) * L ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp5 hC.le) hA.le
      _ = N * (L ^ (1 + ε) * (5 * C)) := by ring
      _ ≤ N * (L ^ (1 + ε) * L ^ ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2 hA.le) hNpos.le
      _ = N * L ^ (1 + 2 * ε) := by rw [hsplit]
      _ ≤ N * (Real.log p) ^ (1 + 2 * ε) := mul_le_mul_of_nonneg_left hpow1 hNpos.le
  first
  | exact (div_le_div_iff₀ hlp hA).mpr key
  | exact (div_le_div_iff hlp hA).mpr key

end ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R10_H1_R1_H2.leaf
