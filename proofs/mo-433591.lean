import OMAStatements.S_mo_433591

open OMA.S_mo_433591

namespace OMA.P_mo_433591
end OMA.P_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  refine ⟨(ZMod.natCast_self _).symm, fun i => by push_cast; ring, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j h => ?_, by simp⟩
  have h' := (ZMod.natCast_eq_natCast_iff' i.val j.val (n+3)).1 h
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h'
  exact Fin.ext h'
