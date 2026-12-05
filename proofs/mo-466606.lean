import OMAStatements.S_mo_466606
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  ext x
  constructor
  · intro _
    exact ⟨Order.succ (ZFSet.rank x), ZFSet.mem_vonNeumann_succ x⟩
  · intro _
    exact ⟨{x}, ZFSet.mem_singleton.2 rfl⟩
