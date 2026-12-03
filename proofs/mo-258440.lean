import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝓑)
    (t := (Finset.univ : Finset V).powersetCard t) (r := fun B T => T ⊆ B)
  have h1 : ∀ B ∈ 𝓑, (Finset.bipartiteAbove (fun B T => T ⊆ B)
      ((Finset.univ : Finset V).powersetCard t) B).card = k.choose t := by
    intro B hB
    have e : Finset.bipartiteAbove (fun B T => T ⊆ B) ((Finset.univ : Finset V).powersetCard t) B =
        B.powersetCard t := by
      ext T; simp [Finset.bipartiteAbove, Finset.mem_powersetCard]; tauto
    rw [e, Finset.card_powersetCard, hk B hB]
  have h2 : ∀ T ∈ (Finset.univ : Finset V).powersetCard t,
      (Finset.bipartiteBelow (fun B T => T ⊆ B) 𝓑 T).card = l := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact hl T hT.2
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, smul_eq_mul] at key
  rw [mul_comm]
  exact key.symm
