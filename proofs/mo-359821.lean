import OMAStatements.S_mo_359821
import Mathlib

/-!
Disproof. For `p = 3` and `n = 1`, `GL(1, 3)` has 2 elements and only `-1` has order
`3^1 - 1 = 2`, so `2 < 2 * 1` fails.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359821.main) := by
  intro h
  have := h 3 Nat.prime_three 1 le_rfl
  simp only [pow_one, Nat.reduceSub] at this
  have e : {g : GL (Fin 1) (ZMod 3) // orderOf g = 2} ≃
      {g : GL (Fin 1) (ZMod 3) // g ≠ 1 ∧ g ^ 2 = 1} :=
    Equiv.subtypeEquivRight fun g =>
      ⟨fun h => ⟨fun h1 => by simp [h1] at h, h ▸ pow_orderOf_eq_one g⟩,
        fun h => orderOf_eq_prime h.2 h.1⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr e] at this
  revert this
  decide
