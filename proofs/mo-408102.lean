import OMAStatements.S_mo_408102
import Mathlib
open OMA.S_mo_408102 in
/-- Every item is a direct integer computation with the explicit classes; the cone statement takes p = d and q = r d - m. -/
theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  simp only [pair, hyperplane, antiCan, nefBoundary, planeTransform, blowupRay, secantRay, tripleInt]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro r C
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨C.d, r * C.d - C.m, by linarith, by linarith, by ring, by ring⟩
    · rintro ⟨p, q, hp, hq, hd, hm⟩
      rw [hd, hm]
      constructor
      · linarith
      · nlinarith
  · intro n c hc; nlinarith
  · intro n c r; constructor <;> intro h <;> nlinarith
  · intro n c r h; nlinarith
  · intro r; ring
  · intro r D; ring
  · intro r; ring
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro D; ring
  · rintro r (rfl | rfl) <;> norm_num
  · intro r hr
    constructor
    · nlinarith
    · intro h5; nlinarith
