import OMAStatements.S_mo_291012
import Mathlib

def P291012.dec : DecidableRel (OMA.S_mo_291012.gridSetoid 2 3 2).r := fun f g =>
  inferInstanceAs (Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
    ∀ i j, g (σ i) (τ j) = f i j))

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  letI : Fintype (Quotient (OMA.S_mo_291012.gridSetoid 2 3 2)) :=
    @Quotient.fintype _ _ (OMA.S_mo_291012.gridSetoid 2 3 2) P291012.dec
  rw [Nat.card_eq_fintype_card]
  decide +kernel
