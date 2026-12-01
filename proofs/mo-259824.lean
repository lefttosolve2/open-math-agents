import OMAStatements.S_mo_259824
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  let G := (⊤ : Subgroup (Equiv.Perm (Fin 2)))
  have ht : ∀ a b : Fin 2, ∃ g ∈ G, g a = b := by
    intro a b
    exact ⟨Equiv.swap a b, by trivial, Equiv.swap_apply_left _ _⟩
  have hc : Nat.card G = 2 := by
    dsimp only [G]
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hp : IsPGroup 2 G := IsPGroup.of_card_dvd_pow (n := 1) (by simp [hc])
  exact h 2 G ht hp.isNilpotent (Equiv.swap 0 1) (by trivial)
    (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
