import OMAStatements.S_mo_491013

namespace OMA.X_mo_491013

open OMA.S_mo_491013

theorem X_main : ¬ (∀ n r : ℕ, 1 ≤ r → (LinearIndependent ℚ (P n r) ↔ n ≤ r)) := by
  intro h
  have hli : LinearIndependent ℚ (P 0 1) := (h 0 1 le_rfl).2 (Nat.zero_le 1)
  have hne := hli.ne_zero (1 : Equiv.Perm (Fin 0))
  haveI : IsEmpty (Fin 1 → Fin 0) := ⟨fun f => (f 0).elim0⟩
  exact hne (Subsingleton.elim _ _)

end OMA.X_mo_491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := OMA.X_mo_491013.X_main
