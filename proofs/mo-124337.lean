import OMAStatements.S_mo_124337
import Mathlib

open OMA.S_mo_124337

private lemma null_cases : ∀ u : ZMod 2 × ZMod 2, u.1 * u.2 = 0 →
    u = (0,0) ∨ u = (0,1) ∨ u = (1,0) := by decide

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  constructor
  · intro S h
    by_cases hz : (0,0) ∈ S
    · have hs : S ⊆ {(0,0)} := by
        intro u hu
        by_contra hn
        have hn' : u ≠ (0,0) := by simpa using hn
        have := h.2 u hu (0,0) hz hn'
        simp at this
      have := Finset.card_le_card hs
      simp at this
      omega
    · have hs : S ⊆ {(0,1), (1,0)} := by
        intro u hu
        rcases null_cases u (h.1 u hu) with rfl | rfl | rfl
        · contradiction
        · simp
        · simp
      exact (Finset.card_le_card hs).trans (by decide)
  · refine ⟨{(0,1), (1,0)}, ?_, by decide⟩
    unfold good
    decide
