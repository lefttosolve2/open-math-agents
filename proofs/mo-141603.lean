import OMAStatements.S_mo_141603
import Mathlib

open OMA.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨by unfold F; fun_prop, by simp [F], ?_, zero_ne_one⟩
  simp [F, Complex.sin_two_pi]
