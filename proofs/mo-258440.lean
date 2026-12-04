import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have e1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = l * (Fintype.card V).choose t := by
    rw [Finset.sum_congr rfl (fun T hT => hl T (Finset.mem_powersetCard.mp hT).2),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]
  have e2 : ∑ B ∈ 𝓑, (((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card
      = 𝓑.card * k.choose t := by
    have h : ∀ B ∈ 𝓑, (((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card
        = k.choose t := by
      intro B hB
      have : ((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)
          = B.powersetCard t := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]; tauto
      rw [this, Finset.card_powersetCard, hk B hB]
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]
  rw [← e1, ← e2]
  simp only [Finset.card_filter]
  exact Finset.sum_comm
