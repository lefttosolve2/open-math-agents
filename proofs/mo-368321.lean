import OMAStatements.S_mo_368321
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_368321.main := fun f g T x t b hf hg hT hT' => ⟨by
    have h := hT'.exp
    rw [hT] at h
    exact h, by
    have h : HasDerivAt (fun y => Real.exp (f y) * g y)
        (Real.exp (f x) * g x * g x + Real.exp (f x) * b) x := ((hf x).exp).mul hg
    exact h.congr_deriv (by ring)⟩
