import OMAStatements.S_mo_368321
import Mathlib

open OMA.S_mo_368321 in
theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT hT'
  refine ⟨?_, ?_⟩
  · have := hT'.exp
    rw [hT] at this
    exact this
  · have := ((hf x).exp).mul hg
    exact this.congr_deriv (by ring)
