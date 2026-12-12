import OMAStatements.S_mo_408102
import Mathlib

/-!
Everything is integer arithmetic once the definitions are unfolded.
Cone duality: the witnesses are `p = C.d` and `q = r * C.d - C.m`.
The remaining items are linear inequalities or polynomial identities.
-/

open OMA.S_mo_408102 in
theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro r C
    simp only [pair, hyperplane, nefBoundary, secantRay, blowupRay]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨C.d, r * C.d - C.m, by linarith, by linarith, by ring, by ring⟩
    · rintro ⟨p, q, hp, hq, h1, h2⟩
      rw [h1, h2]
      constructor <;> linarith
  · intro n c hc
    simp only [pair, antiCan, blowupRay]
    linarith
  · intro n c r
    simp only [pair, antiCan, secantRay]
    constructor <;> intro h <;> linarith
  · intro n c r h
    simp only [pair, antiCan, secantRay]
    linarith
  · intro r
    simp only [tripleInt, nefBoundary]
    ring
  · intro r D
    simp only [tripleInt, nefBoundary, planeTransform]
    ring
  · intro r
    simp only [tripleInt, planeTransform, hyperplane]
    ring
  · decide
  · decide
  · intro D
    simp only [tripleInt, nefBoundary]
    ring
  · rintro r (rfl | rfl) <;> decide
  · intro r h
    simp only [pair, antiCan, secantRay]
    constructor
    · linarith
    · intro h5
      linarith
