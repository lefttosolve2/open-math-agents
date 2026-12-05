import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R4

open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4.H1 := by
  classical
  intro n G hG
  let S : Set ℕ := {k : ℕ | ∀ G' : SimpleGraph (Fin n), G'.CliqueFree 3 →
      ∃ s : Finset (Fin n), G'.IsNIndepSet k s}
  have hS_ne : S.Nonempty := ⟨0, fun _ _ => ⟨∅, by simp, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨n, fun k hk => by
    obtain ⟨I, _, rfl⟩ := hk G hG
    simpa using I.card_le_univ⟩
  have hmem : Erdos151.H n ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨I, hI_ind, hI_card⟩ := hmem G hG
  refine Nat.sInf_le ⟨Iᶜ, ?_, by simp [I.card_compl, hI_card]⟩
  intro t ⟨⟨ht_clq, _⟩, ht_card⟩
  by_contra hdisj
  have hsub : (t : Set (Fin n)) ⊆ (I : Set (Fin n)) := by
    intro v hv
    by_contra hvI
    exact hdisj ⟨v, hv, by simpa using hvI⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp ht_card
  exact hI_ind (hsub hu) (hsub hv) huv (ht_clq hu hv huv)
