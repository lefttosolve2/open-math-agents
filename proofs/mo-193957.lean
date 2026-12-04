import OMAStatements.S_mo_193957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ h
  have hcomm : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
    intro x y
    have hx : x ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
      rw [h]; exact Subgroup.mem_top x
    have hy : y ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
      rw [h]; exact Subgroup.mem_top y
    rw [Subgroup.mem_closure_singleton] at hx hy
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact (Commute.zpow_zpow_self g m n).eq
  have key := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h0 := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) key
  revert h0
  decide
