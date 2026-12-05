import OMAStatements.S_mo_466606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  refine Set.ext fun x => ⟨fun _ => ⟨Order.succ x.rank, ZFSet.mem_vonNeumann.2 (Order.lt_succ _)⟩,
    fun _ => ⟨{x}, ZFSet.mem_singleton.2 rfl⟩⟩
