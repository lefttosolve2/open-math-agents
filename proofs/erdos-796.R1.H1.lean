import OMAReductions.R_erdos_796_R1
import Mathlib

open OMA.S_erdos_796 Filter
open scoped Topology

theorem OMA.solution : OMA.R_erdos_796_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun n => ((g 3 n : ℝ) -
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) - c,
    ?_, ?_⟩
  · have := hc.sub_const c
    rwa [sub_self] at this
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hq : (n : ℝ) / Real.log (n : ℝ) ≠ 0 := (div_pos (by linarith) hl).ne'
    rw [add_sub_cancel, div_mul_cancel₀ _ hq]
    ring
