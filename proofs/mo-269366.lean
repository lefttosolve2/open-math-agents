import OMAStatements.S_mo_269366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269366.main := by
  intro k hk _ h
  let a : OMA.S_mo_269366.NZ k := ⟨fun _ => 1, fun h0 => by
    have := congrFun h0 ⟨0, hk⟩
    simp at this⟩
  obtain ⟨h1, h2⟩ := h a a
  rw [min_self] at h1
  rw [max_self] at h2
  have he : OMA.S_mo_269366.add a a = a := le_antisymm h2 h1
  have := congrFun (congrArg Subtype.val he) ⟨0, hk⟩
  simp [OMA.S_mo_269366.add, a] at this
