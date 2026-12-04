import OMAStatements.S_mo_454325

namespace OMA.X_mo_454325
open OMA.S_mo_454325

variable {X : Type}

def Good (G : GTop X) (U : Set X) (T : Set (Set X)) (F : Set (Set X)) : Prop :=
  F ⊆ G.adm ∧ U ∈ F ∧ (∀ A ∈ F, ∀ W ∈ G.adm, A ⊆ W → W ∈ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧ Disjoint F T

theorem chain_ub (G : GTop X) (U : Set X) (T : Set (Set X)) :
    ∀ c ⊆ {F | Good G U T F}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {F | Good G U T F}, ∀ s ∈ c, s ⊆ ub := by
  intro c hc hch hne
  refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · rintro A ⟨F, hF, hA⟩; exact (hc hF).1 hA
  · obtain ⟨F, hF⟩ := hne; exact ⟨F, hF, (hc hF).2.1⟩
  · rintro A ⟨F, hF, hA⟩ W hW hAW; exact ⟨F, hF, (hc hF).2.2.1 A hA W hW hAW⟩
  · rintro A ⟨F1, hF1, hA⟩ B ⟨F2, hF2, hB⟩
    by_cases hne12 : F1 = F2
    · subst hne12; exact ⟨F1, hF1, (hc hF1).2.2.2.1 A hA B hB⟩
    rcases hch hF1 hF2 hne12 with h | h
    · exact ⟨F2, hF2, (hc hF2).2.2.2.1 A (h hA) B hB⟩
    · exact ⟨F1, hF1, (hc hF1).2.2.2.1 A hA B (h hB)⟩
  · rw [Set.disjoint_left]
    rintro A ⟨F, hF, hA⟩ hAT
    exact Set.disjoint_left.mp (hc hF).2.2.2.2 hA hAT

end OMA.X_mo_454325

open OMA.X_mo_454325 in
theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨U, hUS, hUT⟩ := Set.not_subset.mp hST
  have hUadm : U ∈ G.adm := hS.1 hUS
  have h0 : Good G U T {W | W ∈ G.adm ∧ U ⊆ W} := by
    refine ⟨fun W hW => hW.1, ⟨hUadm, le_rfl⟩, ?_, ?_, ?_⟩
    · rintro A ⟨_, hA⟩ W hW hAW; exact ⟨hW, hA.trans hAW⟩
    · rintro A ⟨hA1, hA2⟩ B ⟨hB1, hB2⟩
      exact ⟨G.inter_mem A B hA1 hB1, Set.subset_inter hA2 hB2⟩
    · rw [Set.disjoint_left]; rintro W ⟨hW, hUW⟩ hWT
      exact hUT (hT.2.1 W hWT U hUadm hUW)
  obtain ⟨M, -, hMmax⟩ := zorn_subset_nonempty {F | Good G U T F} (chain_ub G U T) _ h0
  obtain ⟨⟨hMadm, hUM, hMup, hMinter, hMT⟩, hmax⟩ := hMmax
  have key : ∀ W ∈ G.adm, W ∉ M → ∃ V ∈ M, V ∩ W ∈ T := by
    intro W hW hWM
    by_contra hcon
    push_neg at hcon
    let MW : Set (Set X) := {Z | Z ∈ G.adm ∧ ∃ V ∈ M, V ∩ W ⊆ Z}
    have hgood : Good G U T MW := by
      refine ⟨fun Z hZ => hZ.1, ⟨hUadm, U, hUM, Set.inter_subset_left⟩, ?_, ?_, ?_⟩
      · rintro A ⟨_, V, hV, hVA⟩ Z hZ hAZ; exact ⟨hZ, V, hV, hVA.trans hAZ⟩
      · rintro A ⟨hA, V1, hV1, h1⟩ B ⟨hB, V2, hV2, h2⟩
        refine ⟨G.inter_mem A B hA hB, V1 ∩ V2, hMinter V1 hV1 V2 hV2, ?_⟩
        intro x hx; exact ⟨h1 ⟨hx.1.1, hx.2⟩, h2 ⟨hx.1.2, hx.2⟩⟩
      · rw [Set.disjoint_left]
        rintro Z ⟨hZ, V, hV, hVZ⟩ hZT
        exact hcon V hV (hT.2.1 Z hZT (V ∩ W) (G.inter_mem V W (hMadm hV) hW) hVZ)
    have hsub : M ⊆ MW := fun Z hZ => ⟨hMadm hZ, Z, hZ, Set.inter_subset_left⟩
    have := hmax hgood hsub
    exact hWM (this ⟨hW, U, hUM, Set.inter_subset_right⟩)
  have hprime : ∀ A C, A ∈ M → G.cov A C → ∃ W ∈ C, W ∈ M := by
    intro A C hA hcov
    by_contra hcon
    push_neg at hcon
    have hCadm := G.cov_sub A C hcov
    have hfinC := hfin A C hcov
    have step : ∀ s : Finset (Set X), (↑s ⊆ C) → ∃ V ∈ M, V ⊆ A ∧ ∀ W ∈ s, V ∩ W ∈ T := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨A, hA, le_rfl, by simp⟩
      | insert W s hWs ih =>
        intro hs
        rw [Finset.coe_insert, Set.insert_subset_iff] at hs
        obtain ⟨V, hV, hVA, hVs⟩ := ih hs.2
        obtain ⟨V', hV', hV'T⟩ := key W (hCadm hs.1) (hcon W hs.1)
        have hVV' := hMinter V hV V' hV'
        refine ⟨V ∩ V', hVV', Set.inter_subset_left.trans hVA, ?_⟩
        intro W'' hW''
        rw [Finset.mem_insert] at hW''
        rcases hW'' with h | hW''
        · rw [h]
          exact hT.2.1 _ hV'T _ (G.inter_mem _ _ (hMadm hVV') (hCadm hs.1))
            (fun x hx => ⟨hx.1.2, hx.2⟩)
        · exact hT.2.1 _ (hVs W'' hW'') _ (G.inter_mem _ _ (hMadm hVV') (hCadm (hs.2 hW'')))
            (fun x hx => ⟨hx.1.1, hx.2⟩)
    obtain ⟨V, hV, hVA, hVT⟩ := step hfinC.toFinset (by simp)
    have hcovV := G.cov_pullback A V C hcov (hMadm hV) hVA
    have hVinT : V ∈ T := hT.2.2 V _ hcovV (by
      rintro _ ⟨W, hW, rfl⟩
      exact hVT W (hfinC.mem_toFinset.mpr hW))
    exact Set.disjoint_left.mp hMT hV hVinT
  exact ⟨M, ⟨hMadm, ⟨U, hUM⟩, hMup, hMinter, fun A C hA hcov => hprime A C hA hcov⟩,
    ⟨U, hUS, hUM⟩, hMT⟩
