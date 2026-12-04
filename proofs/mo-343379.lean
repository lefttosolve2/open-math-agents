import OMAStatements.S_mo_343379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h x y hxy
    have hx : x ∈ Finset.univ.filter (fun z => f z = f y) := by simp [hxy]
    have hy : y ∈ Finset.univ.filter (fun z => f z = f y) := by simp
    exact Finset.card_le_one.mp (h (f y)) x hx y hy
  · intro hinj y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.trans hb.symm)
