import OMAStatements.S_mo_334729

namespace OMA.X_mo_334729

open OMA.S_mo_334729

theorem lhs : Nat.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) //
    p.1 * p.2 = 0} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem rhs : ∑ k ∈ Finset.range (1 + 1),
    (Nat.card (ZMod 2)) ^ ((1 - k) * k) * (qbinom (Nat.card (ZMod 2)) 1 k) ^ 2 *
      glOrder (Nat.card (ZMod 2)) k = 2 := by
  rw [Nat.card_zmod]
  decide

theorem X_main : ¬ (∀ (F : Type) [Field F] [Finite F] (m : ℕ),
      Nat.card {p : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F // p.1 * p.2 = 0} =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.card F) ^ ((m - k) * k) * (qbinom (Nat.card F) m k) ^ 2 *
            glOrder (Nat.card F) k) := by
  intro h
  have := h (ZMod 2) 1
  rw [lhs, rhs] at this
  exact absurd this (by norm_num)

end OMA.X_mo_334729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := OMA.X_mo_334729.X_main
