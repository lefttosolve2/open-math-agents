import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1
import Mathlib

namespace OMA.AgentHd

open Filter

theorem logpow_tendsto (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) atTop atTop :=
  (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem key (K L X ε : ℝ) (hL : 0 < L)
    (hX : 0 ≤ X) (hKL : K ≤ L ^ ε) :
    K * X / L ^ (1 + 2 * ε) ≤ X / L ^ (1 + ε) := by
  have hsplit : L ^ (1 + 2 * ε) = L ^ (1 + ε) * L ^ ε := by
    rw [← Real.rpow_add hL]; ring_nf
  have hA : 0 < L ^ (1 + ε) := Real.rpow_pos_of_pos hL _
  have hB : 0 < L ^ ε := Real.rpow_pos_of_pos hL _
  calc K * X / L ^ (1 + 2 * ε) = (K / L ^ ε) * (X / L ^ (1 + ε)) := by
        rw [hsplit]; field_simp
    _ ≤ 1 * (X / L ^ (1 + ε)) := by
        gcongr
        rw [div_le_one hB]; exact hKL
    _ = X / L ^ (1 + ε) := one_mul _

end OMA.AgentHd

open OMA.AgentHd Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.H2 := by
  intro C ε hC hε
  filter_upwards [(logpow_tendsto ε hε).eventually_ge_atTop (2 * C * (2 : ℝ) ^ (1 + 2 * ε)),
    eventually_ge_atTop 3] with N hN hN3 j hj
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set q : ℝ := ((2 ^ j : ℕ) : ℝ) with hq
  have hq2 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * q := by rw [hq]; push_cast; ring
  rw [hq2] at hj
  have hl2 := Real.log_two_lt_d9
  have hl20 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hq0 : 0 < q := by rw [hq]; positivity
  have hLq : Real.log (N : ℝ) / 2 ≤ q := by nlinarith
  set s : ℝ := 1 + 2 * ε with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hpow : (Real.log (N : ℝ) / 2) ^ s ≤ q ^ s :=
    Real.rpow_le_rpow (by positivity) hLq hs0.le
  have hdiv : (Real.log (N : ℝ) / 2) ^ s = Real.log (N : ℝ) ^ s / (2 : ℝ) ^ s :=
    Real.div_rpow hL.le (by norm_num) s
  have hLs : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos hL _
  have h2s : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  calc 2 * C * (N : ℝ) / q ^ s ≤ 2 * C * (N : ℝ) / (Real.log (N : ℝ) / 2) ^ s := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = (2 * C * (2 : ℝ) ^ s) * (N : ℝ) / Real.log (N : ℝ) ^ s := by
        rw [hdiv]; field_simp
    _ ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) :=
        key _ _ _ ε hL (by linarith) hN
