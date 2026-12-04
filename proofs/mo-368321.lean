import OMAStatements.S_mo_368321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT0 hT
  refine ⟨?_, ?_⟩
  · have h := hT.exp
    rw [hT0] at h
    exact h
  · have h : HasDerivAt (fun y => Real.exp (f y) * g y)
        (Real.exp (f x) * g x * g x + Real.exp (f x) * b) x := ((hf x).exp).mul hg
    have e : Real.exp (f x) * (b + g x ^ 2)
        = Real.exp (f x) * g x * g x + Real.exp (f x) * b := by ring
    rw [e]
    exact h
