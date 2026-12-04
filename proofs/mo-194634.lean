import OMAStatements.S_mo_194634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun y => -φ y) (-d) x := h.neg
  have h2 : HasDerivAt (fun y => Real.exp (-φ y)) (Real.exp (-φ x) * -d) x := h1.exp
  have h3 : HasDerivAt (fun y => c * Real.exp (-φ y)) (c * (Real.exp (-φ x) * -d)) x :=
    h2.const_mul c
  exact h3.congr_deriv (by ring)
