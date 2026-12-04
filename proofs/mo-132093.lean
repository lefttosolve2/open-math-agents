import OMAStatements.S_mo_132093
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun _ _ _ _ => by ring, fun a b c d h => ?_⟩
  have ha := h 1 0 1 0
  have hb := h 1 0 0 1
  have hc := h 0 1 1 0
  have hd := h 0 1 0 1
  simp at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩
