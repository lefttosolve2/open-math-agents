import OMAStatements.S_mo_216166
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  intro bracket
  simp only [bracket]
  refine ⟨by simp, ?_, ?_⟩ <;> simp <;> ring
