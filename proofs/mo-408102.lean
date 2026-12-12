-- Upstream: statements/mo-408102.lean (declaration OMA.S_mo_408102.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_408102
import Mathlib

open OMA.S_mo_408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  simp only [pair, hyperplane, antiCan, nefBoundary, planeTransform, blowupRay, secantRay, tripleInt]
  refine ⟨⟨fun r C => ⟨fun h => ⟨C.d, r * C.d - C.m, by linarith, by linarith, by ring, by ring⟩, ?_⟩,
    fun n c hc => by linarith, fun n c r => ⟨fun h => by linarith, fun h => by linarith⟩,
    fun n c r h => by linarith⟩, ⟨fun r => by ring, fun r D => by ring, fun r => by ring⟩,
    ⟨⟨by norm_num, by norm_num, fun D => by ring⟩, ?_, fun r hr => ⟨by linarith, fun h => by linarith⟩⟩⟩
  · rintro ⟨p, q, hp, hq, h1, h2⟩
    rw [h1, h2]
    constructor <;> nlinarith
  · rintro r (rfl | rfl) <;> norm_num
