import OMAStatements.S_mo_199848
import Mathlib

open OMA.S_mo_199848


theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [u], ?_, ?_⟩
  · have e : (fun τ => u p b s τ x) = fun τ => (p*x+b) + (s * Real.sqrt (1+p^2)) * τ := by
      funext τ; simp only [u]; try ring
    rw [e]
    simpa using ((hasDerivAt_id' t).const_mul (s * Real.sqrt (1 + p^2))).const_add (p*x+b)
  · have e : (fun y => u p b s t y) = fun y => p * y + (b + s * Real.sqrt (1+p^2) * t) := by
      funext y; simp only [u]; try ring
    rw [e]
    simpa using ((hasDerivAt_id' x).const_mul p).add_const (b + s * Real.sqrt (1+p^2) * t)
