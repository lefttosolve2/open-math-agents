import OMAStatements.S_mo_449195
import Mathlib

open OMA.S_mo_449195

theorem OMA.solution : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hb n
  have : ∀ x, bar (bar x) = x := hb
  refine ⟨fun p q h x => ?_, fun p q r h h' x => ?_, fun p q r s h h' h'' x => ?_⟩ <;>
    funext j <;> simp only [sigma, tau, Fin.ext_iff] <;> grind (splits := 60)
