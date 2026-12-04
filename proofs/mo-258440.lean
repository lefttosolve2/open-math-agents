import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have h1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = l * (Fintype.card V).choose t := by
    rw [Finset.sum_const_nat (fun T hT => hl T (Finset.mem_powersetCard.mp hT).2),
      Finset.card_powersetCard, Finset.card_univ, mul_comm]
  have key : ∀ B ∈ 𝓑,
      (((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card = k.choose t := by
    intro B hB
    have hEq : ((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)
        = B.powersetCard t := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨-, hc⟩, hs⟩
        exact ⟨hs, hc⟩
      · rintro ⟨hs, hc⟩
        exact ⟨⟨Finset.subset_univ T, hc⟩, hs⟩
    rw [hEq, Finset.card_powersetCard, hk B hB]
  have h2 : ∑ B ∈ 𝓑, (((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card
      = 𝓑.card * k.choose t := by
    rw [Finset.sum_const_nat key]
  have h3 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = ∑ B ∈ 𝓑, (((Finset.univ : Finset V).powersetCard t).filter (fun T => T ⊆ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← h1, h3, h2]
