import OMAStatements.S_mo_186445
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J hJ
  have h0 := hJ (Pi.single 0 1) (by
    intro h
    have := congrFun h 0
    simp at this)
  have h1 := hJ (Pi.single 1 1) (by
    intro h
    have := congrFun h 1
    simp at this)
  have h2 := hJ (Pi.single 2 1) (by
    intro h
    have := congrFun h 2
    simp at this)
  simp [Fin.sum_univ_three, Pi.single_apply] at h0 h1 h2
  rw [Fin.sum_univ_three]
  linarith
