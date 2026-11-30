import OMAReductions.R_Erdos749_erdos_749_R2
import Mathlib

-- READY step Erdos749.erdos_749.R2.H1 | PR 115045 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics Set Pointwise AdditiveCombinatorics in
theorem OMA.solution : OMA.R_Erdos749_erdos_749_R2.H1 := by
  intro h ε hε
  obtain ⟨A, hA, C, hC⟩ := h ε hε
  refine ⟨A, hA, ?_⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Real.norm_natCast, norm_one, mul_one]
  exact_mod_cast hC n
