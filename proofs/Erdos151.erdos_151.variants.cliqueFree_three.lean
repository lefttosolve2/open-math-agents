import FormalConjectures.ErdosProblems.«151»

/-!
Adapted from the merged proof credited to Genbox, using the version shortened
by MMexicann at commit 8da583074d0. Licensed under Apache-2.0.
-/

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.cliqueFree_three := λ n G g ↦
  let ⟨I, i, r⟩ := (Nat.sSup_mem ⟨0, λ _ _ ↦ ⟨∅, by simp, rfl⟩⟩
    ⟨_, λ _ h ↦ let ⟨s, i⟩ := h G g; i.2 ▸ s.card_le_univ⟩ :
    Erdos151.H n ∈ _) G g
  csInf_le' ⟨Iᶜ, λ t ⟨⟨c, _⟩, d⟩ ↦ by
    simp_all [Set.Pairwise]
    grind [Finset.one_lt_card], by simp [I.card_compl, r]; rfl⟩
