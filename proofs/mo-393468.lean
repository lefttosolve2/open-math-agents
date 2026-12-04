import OMAStatements.S_mo_393468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hpQ hp
  refine le_trans ?_ (MvPolynomial.schwartz_zippel_sup_sum hp A)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0) ⊆
      (Fintype.piFinset A).filter (fun x => MvPolynomial.eval x p = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 p hpQ⟩
  exact_mod_cast Finset.card_le_card hsub
