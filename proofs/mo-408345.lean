import OMAStatements.S_mo_408345
import Mathlib


open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj A A' B i f r
  constructor
  · intro h
    rw [← h]
    exact (adj.homEquiv_naturality_left_symm i r).symm
  · intro h
    have h' := congrArg (adj.homEquiv A B) h
    simp only [Equiv.apply_symm_apply] at h'
    rw [adj.homEquiv_naturality_left i ((adj.homEquiv A' B).symm r)] at h'
    simpa [Equiv.apply_symm_apply] using h'
