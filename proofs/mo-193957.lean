import OMAStatements.S_mo_193957
import Mathlib

open OMA.S_mo_193957 in
theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ h
  have comm : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    have ha : a ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by rw [h]; trivial
    have hb : b ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by rw [h]; trivial
    rw [Subgroup.mem_closure_singleton] at ha hb
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact zpow_mul_comm g m n
  have := comm (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert this
  decide
