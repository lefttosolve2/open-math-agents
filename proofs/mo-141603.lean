import OMAStatements.S_mo_141603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · show Differentiable ℂ (fun z : ℂ => 1 - z + Complex.sin (2 * Real.pi * z))
    fun_prop
  · simp [OMA.S_mo_141603.F]
  · simp [OMA.S_mo_141603.F, Complex.sin_two_pi]
