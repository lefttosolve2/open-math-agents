import OMAStatements.S_mo_501482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun a => (a, a.1 && a.2), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    revert a b
    decide
  · refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · intro b a
      revert b a
      decide
    · intro b c
      revert b c
      decide
    · funext b
      cases b <;> rfl
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · intro b a
      revert b a
      decide
    · intro b c
      revert b c
      decide
    · funext b
      cases b <;> rfl
  · rintro ⟨_, l, r, hl, hr, hcomp⟩
    have h1 : l (true, true) = (true, true) := by
      apply le_antisymm
      · exact (hl (true, true) (true, true)).2 le_rfl
      · exact (hl (true, true) (l (true, true))).1 le_rfl
    have h2 : r (true, true) ≤ ((true, true), false) :=
      (hr (true, true) ((true, true), false)).2 le_rfl
    have h3 := congrFun hcomp (true, true)
    simp only [Function.comp, id, h1] at h3
    rw [← h3] at h2
    revert h2
    decide
