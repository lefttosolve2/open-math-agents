import OMAStatements.S_mo_343379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    apply Finite.injective_iff_bijective.mp
    intro x x' hxx
    exact Finset.card_le_one.mp (h (f x)) x (by simp) x' (by simp [hxx])
  · intro hb y
    apply Finset.card_le_one.mpr
    intro a ha b hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
    exact hb.1 (ha.trans hb'.symm)
