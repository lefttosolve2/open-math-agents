import OMAStatements.S_mo_343379
import Mathlib

-- Fibres of size at most one mean f is injective (Finset.card_le_one), and an injective
-- self-map of a finite type is bijective.

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h a b hab
    have := Finset.card_le_one.mp (h (f b)) a (by simp [hab]) b (by simp)
    exact this
  · intro hf y
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact hf (ha.2.trans hb.2.symm)
