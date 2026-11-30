import OMAStatements.S_mo_209609
import Mathlib

open OMA.S_mo_209609

theorem OMA.solution : type_of% @OMA.S_mo_209609.main := by
  intro k a b y hk hy
  have h : HasDerivAt (fun t : ℝ => k * t) k y := by
    simpa using (hasDerivAt_id y).const_mul k
  refine ⟨h, ?_⟩
  rw [h.deriv]
  field_simp
  ring
