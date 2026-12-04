import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have hfilt : ∀ B : Finset V,
      (Finset.powersetCard t Finset.univ).filter (fun T => T ⊆ B) = Finset.powersetCard t B := by
    intro B
    ext T
    simp [Finset.mem_powersetCard, and_comm]
  have h1 : ∑ T ∈ Finset.powersetCard t Finset.univ, (𝓑.filter (fun B => T ⊆ B)).card =
      l * (Fintype.card V).choose t := by
    rw [Finset.sum_congr rfl (fun T hT => hl T (Finset.mem_powersetCard.1 hT).2), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 : ∑ B ∈ 𝓑, ((Finset.powersetCard t Finset.univ).filter (fun T => T ⊆ B)).card =
      𝓑.card * k.choose t := by
    calc ∑ B ∈ 𝓑, ((Finset.powersetCard t Finset.univ).filter (fun T => T ⊆ B)).card
          = ∑ _B ∈ 𝓑, k.choose t :=
            Finset.sum_congr rfl fun B hB => by rw [hfilt B, Finset.card_powersetCard, hk B hB]
      _ = 𝓑.card * k.choose t := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : ∑ T ∈ Finset.powersetCard t Finset.univ, (𝓑.filter (fun B => T ⊆ B)).card =
      ∑ B ∈ 𝓑, ((Finset.powersetCard t Finset.univ).filter (fun T => T ⊆ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← h1, h3, h2]
