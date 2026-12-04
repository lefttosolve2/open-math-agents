import OMAStatements.S_mo_269021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => ?_, fun k hk => ⟨?_, by ring, ?_⟩⟩
  · simp only [OMA.S_mo_269021.rot]
    ring
  · simp only [OMA.S_mo_269021.rot]
    rw [Prod.mk.injEq]
    constructor <;> ring
  · intro h
    have h2 := congrArg Prod.snd h
    simp at h2
    omega
