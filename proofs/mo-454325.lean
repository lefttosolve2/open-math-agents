import OMAStatements.S_mo_454325

open OMA.S_mo_454325

namespace OMA.P_mo_454325

theorem main' (X : Type) (G : GTop X) (hfin : ∀ U C, G.cov U C → C.Finite)
    (S T : Set (Set X)) (hS : G.IsClosedSieve S) (hT : G.IsClosedSieve T) (hST : ¬ S ⊆ T) :
    ∃ F : Set (Set X), G.IsPoint F ∧ (S ∩ F).Nonempty ∧ Disjoint F T := by
  obtain ⟨U₀, hU₀S, hU₀T⟩ := Set.not_subset.mp hST
  obtain ⟨hTadm, hTdown, hTcov⟩ := hT
  have hU₀adm : U₀ ∈ G.adm := hS.1 hU₀S
  let P : Set (Set (Set X)) := {F | F ⊆ G.adm ∧ (∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧ ∀ V ∈ F, V ∉ T}
  have hF₀ : {W | W ∈ G.adm ∧ U₀ ⊆ W} ∈ P := by
    refine ⟨fun W hW => hW.1, fun U hU W hW hUW => ⟨hW, hU.2.trans hUW⟩,
      fun U hU V hV => ⟨G.inter_mem U V hU.1 hV.1, Set.subset_inter hU.2 hV.2⟩,
      fun V hV hVT => hU₀T (hTdown V hVT U₀ hU₀adm hV.2)⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro U ⟨F, hF, hU⟩
      exact (hc hF).1 hU
    · rintro U ⟨F, hF, hU⟩ W hW hUW
      exact ⟨F, hF, (hc hF).2.1 U hU W hW hUW⟩
    · rintro U ⟨F1, hF1, hU⟩ V ⟨F2, hF2, hV⟩
      rcases hch.total hF1 hF2 with h | h
      · exact ⟨F2, hF2, (hc hF2).2.2.1 U (h hU) V hV⟩
      · exact ⟨F1, hF1, (hc hF1).2.2.1 U hU V (h hV)⟩
    · rintro V ⟨F, hF, hV⟩
      exact (hc hF).2.2.2 V hV
  obtain ⟨F, hF₀F, hFmax⟩ := zorn_subset_nonempty P hchain _ hF₀
  obtain ⟨hFadm, hFup, hFinter, hFT⟩ := hFmax.1
  have hU₀F : U₀ ∈ F := hF₀F ⟨hU₀adm, subset_rfl⟩
  have hstep : ∀ W ∈ G.adm, W ∉ F → ∃ A ∈ F, A ∩ W ∈ T := by
    intro W hW hWF
    by_contra hne
    have hne' : ∀ A ∈ F, A ∩ W ∉ T := fun A hA hAT => hne ⟨A, hA, hAT⟩
    have hF'P : {V | V ∈ G.adm ∧ ∃ A ∈ F, A ∩ W ⊆ V} ∈ P := by
      refine ⟨fun V hV => hV.1, ?_, ?_, ?_⟩
      · rintro U ⟨_, A, hA, hAU⟩ V hV hUV
        exact ⟨hV, A, hA, hAU.trans hUV⟩
      · rintro U ⟨hUadm, A, hA, hAU⟩ V ⟨hVadm, B, hB, hBV⟩
        refine ⟨G.inter_mem U V hUadm hVadm, A ∩ B, hFinter A hA B hB, ?_⟩
        intro x hx
        exact ⟨hAU ⟨hx.1.1, hx.2⟩, hBV ⟨hx.1.2, hx.2⟩⟩
      · rintro V ⟨_, A, hA, hAV⟩ hVT
        exact hne' A hA (hTdown V hVT _ (G.inter_mem A W (hFadm hA) hW) hAV)
    have hFF' : F ⊆ {V | V ∈ G.adm ∧ ∃ A ∈ F, A ∩ W ⊆ V} :=
      fun V hV => ⟨hFadm hV, V, hV, Set.inter_subset_left⟩
    have hsub := hFmax.2 hF'P hFF'
    exact hWF (hsub ⟨hW, U₀, hU₀F, Set.inter_subset_right⟩)
  have key : ∀ U ∈ F, ∀ C : Set (Set X), C.Finite → C ⊆ G.adm → (∀ W ∈ C, W ∉ F) →
      ∃ A ∈ F, A ⊆ U ∧ ∀ W ∈ C, A ∩ W ∈ T := by
    intro U hU C hC
    refine Set.Finite.induction_on (motive := fun C _ => C ⊆ G.adm → (∀ W ∈ C, W ∉ F) →
      ∃ A ∈ F, A ⊆ U ∧ ∀ W ∈ C, A ∩ W ∈ T) C hC ?_ ?_
    · intro _ _
      exact ⟨U, hU, subset_rfl, fun W hW => absurd hW (Set.notMem_empty W)⟩
    · intro W C' _ _ ih hadm hnot
      obtain ⟨A, hA, hAU, hAT⟩ := ih (fun x hx => hadm (Set.mem_insert_of_mem _ hx))
        (fun x hx => hnot x (Set.mem_insert_of_mem _ hx))
      obtain ⟨B, hB, hBT⟩ := hstep W (hadm (Set.mem_insert _ _)) (hnot W (Set.mem_insert _ _))
      refine ⟨A ∩ B, hFinter A hA B hB, Set.inter_subset_left.trans hAU, ?_⟩
      intro W' hW'
      have hABadm : (A ∩ B) ∩ W' ∈ G.adm :=
        G.inter_mem _ _ (hFadm (hFinter A hA B hB)) (hadm hW')
      rcases Set.mem_insert_iff.mp hW' with h | h
      · rw [h] at hABadm ⊢
        exact hTdown _ hBT _ hABadm (fun x hx => ⟨hx.1.2, hx.2⟩)
      · exact hTdown _ (hAT W' h) _ hABadm (fun x hx => ⟨hx.1.1, hx.2⟩)
  refine ⟨F, ⟨hFadm, ⟨U₀, hU₀F⟩, hFup, hFinter, ?_⟩, ⟨U₀, hU₀S, hU₀F⟩,
    Set.disjoint_left.mpr hFT⟩
  intro U C hU hcov
  by_contra hno
  have hno' : ∀ W ∈ C, W ∉ F := fun W hW hWF => hno ⟨W, hW, hWF⟩
  obtain ⟨A, hA, hAU, hAT⟩ := key U hU C (hfin U C hcov) (G.cov_sub U C hcov) hno'
  have hcovA := G.cov_pullback U A C hcov (hFadm hA) hAU
  have hAinT : A ∈ T := hTcov A _ hcovA (by
    rintro _ ⟨W, hW, rfl⟩
    exact hAT W hW)
  exact hFT A hA hAinT

end OMA.P_mo_454325

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  exact OMA.P_mo_454325.main' X G hfin S T hS hT hST
