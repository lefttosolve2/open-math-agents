import OMAStatements.S_mo_193957
open OMA.S_mo_193957
open Equiv
namespace OMAAux_S_mo_193957
open Equiv
theorem main_aux : ∀ g : Equiv.Perm (Fin 3), g * g = 1 →
    Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) ≠ ⊤  := by
  intro g hg h
  have comm : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    have key : ∀ z : Equiv.Perm (Fin 3), z ∈ Subgroup.zpowers g := by
      intro z
      rw [Subgroup.zpowers_eq_closure, h]; trivial
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (key a)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (key b)
    rw [← zpow_add, ← zpow_add, add_comm]
  exact absurd (comm (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
end OMAAux_S_mo_193957

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by exact @OMAAux_S_mo_193957.main_aux
