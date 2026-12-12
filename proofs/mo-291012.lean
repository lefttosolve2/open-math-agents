import OMAStatements.S_mo_291012

open OMA.S_mo_291012

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  constructor
  · letI : DecidableRel (gridSetoid 2 3 2).r := by
      intro f g
      change Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
        ∀ i j, g (σ i) (τ j) = f i j)
      infer_instance
    rw [Nat.card_eq_fintype_card]
    decide
  · norm_num
