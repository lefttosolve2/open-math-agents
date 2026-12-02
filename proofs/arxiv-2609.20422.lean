import OMAStatements.S_arxiv_2609_20422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 hc
  have hex : ∃ j ∈ Finset.Icc 1 k, j ∉ M := by
    by_contra hne
    push Not at hne
    have := Finset.card_le_card (show Finset.Icc 1 k ⊆ M from hne)
    simp at this
    omega
  obtain ⟨j, hj, hjM⟩ := hex
  rw [Finset.mem_Icc] at hj
  apply Finset.card_le_card_of_injOn (fun i => if i < j then i else i - 1)
  · intro i hi
    have hi' := hM hi
    rw [Finset.mem_Icc] at hi'
    have hij : i ≠ j := fun h => hjM (h ▸ hi)
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨i, hi, ?_⟩, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  · intro a ha b hb hab
    have ha' := hM ha
    have hb' := hM hb
    rw [Finset.mem_coe, Finset.mem_Icc] at *
    have haj : a ≠ j := fun h => hjM (h ▸ ha)
    have hbj : b ≠ j := fun h => hjM (h ▸ hb)
    simp only at hab
    split_ifs at hab <;> omega
