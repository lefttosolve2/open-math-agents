import OMAStatements.S_mo_298284
import Mathlib

open OMA.S_mo_298284


theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, ?_⟩
  · have h2 := (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
    have h3 := hf.mul h2
    rw [Real.rpow_zero, one_mul, mul_one] at h3
    exact h3
  · intro hc1 h0 h
    have h4 : f 0 * Real.log c = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h' | h'
    · exact h0 h'
    · rcases Real.log_eq_zero.mp h' with h'' | h'' | h''
      · linarith
      · exact hc1 h''
      · linarith
