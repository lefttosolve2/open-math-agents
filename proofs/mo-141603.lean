import OMAStatements.S_mo_141603
import Mathlib

open OMA.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · unfold F
    fun_prop
  · simp [F]
  · simpa [F, ← Complex.ofReal_sin, ← Complex.ofReal_mul] using congrArg Complex.ofReal Real.sin_two_pi
