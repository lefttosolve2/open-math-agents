import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1
import Mathlib

-- Step Erdos663.erdos_663.R1.H2.R1.H1: hypothesis H1 of reduction Erdos663.erdos_663.R1.H2.R1

/-!
Bridge. Taking logarithms in `exp (m q) < n ^ (m + 1)` (the right side is positive because the
left side is) gives `m q < (m + 1) log n`, that is `q < (1 + 1 / m) log n`.
-/

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos663_erdos_663_R1_H2_R1.H1
  intro h k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, hq, hdiv, hexp⟩ := hN n hn
  refine ⟨q, hq, hdiv, ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) ^ (m + 1) := lt_trans (Real.exp_pos _) hexp
  have hlog := (Real.lt_log_iff_exp_lt hpos).mpr hexp
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show (1 + 1 / (m : ℝ)) * Real.log n = ((m : ℝ) + 1) * Real.log n / m by
    field_simp]
  rw [lt_div_iff₀ hm']
  linarith
