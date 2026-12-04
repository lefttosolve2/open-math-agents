import OMAStatements.S_mo_298284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, ?_⟩
  · have h2 : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0 : ℝ) * Real.log c) 0 :=
      (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => f s * c ^ s)
        (d * c ^ (0 : ℝ) + f 0 * (c ^ (0 : ℝ) * Real.log c)) 0 := hf.fun_mul h2
    refine h3.congr_deriv ?_
    rw [Real.rpow_zero]
    ring
  · intro hc1 hf0 h
    have h0 : f 0 * Real.log c = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hf0 h1
    · exact hc1 (Real.eq_one_of_pos_of_log_eq_zero hc h1)
