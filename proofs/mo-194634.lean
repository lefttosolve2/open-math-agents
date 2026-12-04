import OMAStatements.S_mo_194634
import Mathlib

-- Chain rule for c * exp (-φ), then the two terms cancel.

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun y => Real.exp (-φ y)) (Real.exp (-φ x) * (-d)) x := h.neg.exp
  have h2 := h1.const_mul c
  have e : c * (Real.exp (-φ x) * (-d)) = -d * (c * Real.exp (-φ x)) := by ring
  rw [e] at h2
  exact h2
