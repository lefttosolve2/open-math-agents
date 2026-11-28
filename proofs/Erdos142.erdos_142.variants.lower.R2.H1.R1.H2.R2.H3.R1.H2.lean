import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1
import Mathlib

-- Scratch proof for Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H2
-- Summability of exp(-c * (log (log (2^m)))^(1 + η)) along dyadic scales.

namespace Scratch37298H2

open Filter Real

theorem dyadic_loglog_summable :
    ∀ c η : ℝ, 0 < c → 0 < η →
      Summable (fun m : ℕ ↦ Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ m)) ^ (1 + η))) := by
  intro c η hc hη
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_m : Tendsto (fun m : ℕ => Real.log ((m : ℝ) * Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
  have hpow_atTop : Tendsto (fun m : ℕ => Real.log ((m : ℝ) * Real.log 2) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp hlog_m
  have hp : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hM : Tendsto (fun m : ℕ => (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog2
  refine Summable.of_norm_bounded_eventually_nat hp ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (-2 * Real.log (Real.log 2))),
    hlog_m.eventually (eventually_ge_atTop (1 : ℝ)),
    hpow_atTop.eventually (eventually_ge_atTop (4 / c))] with m hm hlm2 hlm1 hpow
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hll_eq : Real.log (Real.log ((2 : ℝ) ^ m)) = Real.log ((m : ℝ) * Real.log 2) := by
    rw [Real.log_pow]
  have hlm_ge_half : (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ Real.log ((m : ℝ) * Real.log 2) := by
    change -2 * Real.log (Real.log 2) ≤ Real.log (m : ℝ) at hlm2
    rw [Real.log_mul hm_pos.ne' hlog2.ne']
    linarith
  have hterm : 2 * Real.log (m : ℝ) ≤ c * Real.log ((m : ℝ) * Real.log 2) ^ (1 + η) := by
    have hsplit : Real.log ((m : ℝ) * Real.log 2) ^ (1 + η) =
        Real.log ((m : ℝ) * Real.log 2) * Real.log ((m : ℝ) * Real.log 2) ^ η := by
      rw [Real.rpow_add (by linarith : 0 < Real.log ((m : ℝ) * Real.log 2)), Real.rpow_one]
    rw [hsplit]
    have h4 : 4 ≤ c * Real.log ((m : ℝ) * Real.log 2) ^ η := by
      have := mul_le_mul_of_nonneg_left hpow hc.le
      have heq : c * (4 / c) = 4 := by field_simp
      linarith
    have h1 : 4 * Real.log ((m : ℝ) * Real.log 2) ≤
        c * (Real.log ((m : ℝ) * Real.log 2) * Real.log ((m : ℝ) * Real.log 2) ^ η) := by
      have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ Real.log ((m : ℝ) * Real.log 2))
      linarith
    linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, hll_eq]
  calc Real.exp (-c * Real.log ((m : ℝ) * Real.log 2) ^ (1 + η))
      ≤ Real.exp (-(2 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (2 * Real.log (m : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
        congr 1
        rw [Real.rpow_def_of_pos hm_pos, mul_comm]

end Scratch37298H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := Scratch37298H2.dyadic_loglog_summable
