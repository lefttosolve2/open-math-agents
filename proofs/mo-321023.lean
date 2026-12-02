import OMAStatements.S_mo_321023
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  have key := (h (Equiv.Perm (Fin 3)) 6 (by norm_num) (Equiv.swap 0 1)).1 (by
    intro g
    have h6 : ∀ x : Equiv.Perm (Fin 3), x ^ 6 = 1 := by
      intro x
      have := pow_card_eq_one (G := Equiv.Perm (Fin 3)) (x := x)
      simpa [Fintype.card_perm, Nat.factorial] using this
    simp [h6])
  have hc := Subgroup.mem_center_iff.mp key.1 (Equiv.swap 1 2)
  revert hc
  decide
