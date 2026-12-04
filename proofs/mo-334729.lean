import OMAStatements.S_mo_334729

open OMA.S_mo_334729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro H
  have h := H (ZMod 2) 1
  have hcardF : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hlhs :
      Nat.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) // p.1 * p.2 = 0} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hlhs, hcardF] at h
  have hrhs :
      (∑ k ∈ Finset.range (1 + 1), 2 ^ ((1 - k) * k) * (qbinom 2 1 k) ^ 2 * glOrder 2 k) = 2 := by
    decide
  rw [hrhs] at h
  omega
