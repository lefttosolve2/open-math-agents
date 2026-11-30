import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R2
import Mathlib

-- READY step Erdos59.erdos_59.variants.big_o.R2.H1 | PR 117743 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R2.H1 := by
  intro h k H hH
  obtain ⟨C, hC, hev⟩ := h k H hH
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  filter_upwards [hev] with n hn
  have e : ((C * SimpleGraph.extremalNumber n H : ℕ) : ℝ) =
      (C : ℝ) * (SimpleGraph.extremalNumber n H : ℝ) := by push_cast; ring
  rw [← e, Real.rpow_natCast]
  exact_mod_cast hn
