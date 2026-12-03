import OMAStatements.S_mo_343379
import Mathlib

open OMA.S_mo_343379


theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    exact Finset.card_le_one.1 (h (f b)) a (by simp [hab]) b (by simp)
  · intro hb y
    rw [Finset.card_le_one]
    intro a ha b hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
    exact hb.1 (ha.trans hb'.symm)
