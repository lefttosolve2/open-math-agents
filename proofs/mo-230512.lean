import OMAStatements.S_mo_230512

namespace OMA.P_mo_230512
open OMA.S_mo_230512

theorem solution : ∀ (R : Type) [Semiring R] (N : ℕ) (U : ℕ → Matrix (Fin 4) (Fin 4) R),
    3 ≤ N →
    (∀ i j, 1 ≤ i → j ≤ N → i + 1 < j → U i * U j = U j * U i) →
    U 1 * U N = U N * U 1 := by
  intro R _ N U hN hcomm
  exact hcomm 1 N le_rfl le_rfl (by omega)

end OMA.P_mo_230512

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := OMA.P_mo_230512.solution
