import OMAStatements.S_mo_454325
import Mathlib

structure OMAGood {X : Type} (G : OMA.S_mo_454325.GTop X) (T : Set (Set X)) (U : Set X)
    (F : Set (Set X)) : Prop where
  sub : F ⊆ G.adm
  up : ∀ A ∈ F, ∀ W ∈ G.adm, A ⊆ W → W ∈ F
  cap : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  base : U ∈ F
  dis : Disjoint F T

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨U, hUS, hUT⟩ := Set.not_subset.1 hST
  have hUa : U ∈ G.adm := hS.1 hUS
  have h0 : OMAGood G T U {W | W ∈ G.adm ∧ U ⊆ W} := by
    refine ⟨fun W h => h.1, ?_, ?_, ⟨hUa, subset_rfl⟩, ?_⟩
    · rintro A ⟨_, hA⟩ W hW hAW
      exact ⟨hW, hA.trans hAW⟩
    · rintro A ⟨hA, hA'⟩ B ⟨hB, hB'⟩
      exact ⟨G.inter_mem _ _ hA hB, Set.subset_inter hA' hB'⟩
    · exact Set.disjoint_left.2 fun W h hW => hUT (hT.2.1 W hW U hUa h.2)
  have zorn : ∀ c ⊆ {F | OMAGood G T U F}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {F | OMAGood G T U F}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    have g : ∀ s ∈ c, OMAGood G T U s := fun s hs => hc hs
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    refine ⟨Set.sUnion_subset fun s hs => (g s hs).sub, ?_, ?_, ?_,
      Set.disjoint_sUnion_left.2 fun s hs => (g s hs).dis⟩
    · rintro A ⟨s, hs, hA⟩ W hW hAW
      exact ⟨s, hs, (g s hs).up A hA W hW hAW⟩
    · rintro A ⟨s, hs, hA⟩ B ⟨t, ht, hB⟩
      rcases hch.total hs ht with h | h
      · exact ⟨t, ht, (g t ht).cap A (h hA) B hB⟩
      · exact ⟨s, hs, (g s hs).cap A hA B (h hB)⟩
    · obtain ⟨s, hs⟩ := hne
      exact ⟨s, hs, (g s hs).base⟩
  obtain ⟨M, -, hM⟩ := zorn_subset_nonempty {F | OMAGood G T U F} zorn _ h0
  have g : OMAGood G T U M := hM.1
  refine ⟨M, ⟨g.sub, ⟨U, g.base⟩, g.up, g.cap, ?_⟩, ⟨U, hUS, g.base⟩, g.dis⟩
  intro V C hV hC
  by_contra hno
  have step : ∀ W ∈ C, ∃ B ∈ M, B ∩ W ∈ T := by
    intro W hW
    have key : ¬ Disjoint {Z | Z ∈ G.adm ∧ ∃ A ∈ M, A ∩ W ⊆ Z} T := by
      intro hd
      have hsub : M ⊆ {Z | Z ∈ G.adm ∧ ∃ A ∈ M, A ∩ W ⊆ Z} :=
        fun Z hZ => ⟨g.sub hZ, Z, hZ, Set.inter_subset_left⟩
      have g' : OMAGood G T U {Z | Z ∈ G.adm ∧ ∃ A ∈ M, A ∩ W ⊆ Z} := by
        refine ⟨fun Z h => h.1, ?_, ?_, hsub g.base, hd⟩
        · rintro Z ⟨_, A, hA, h⟩ Y hY hZY
          exact ⟨hY, A, hA, h.trans hZY⟩
        · rintro Z ⟨hZ, A, hA, h⟩ Y ⟨hY, B, hB, h'⟩
          refine ⟨G.inter_mem _ _ hZ hY, A ∩ B, g.cap A hA B hB, Set.subset_inter ?_ ?_⟩
          · exact (Set.inter_subset_inter_left _ Set.inter_subset_left).trans h
          · exact (Set.inter_subset_inter_left _ Set.inter_subset_right).trans h'
      have hWM : W ∈ M :=
        hM.2 g' hsub ⟨G.cov_sub _ _ hC hW, V, hV, Set.inter_subset_right⟩
      exact hno ⟨W, hW, hWM⟩
    obtain ⟨Z, ⟨_, A, hA, h⟩, hZT⟩ := Set.not_disjoint_iff.1 key
    exact ⟨A, hA, hT.2.1 Z hZT _ (G.inter_mem _ _ (g.sub hA) (G.cov_sub _ _ hC hW)) h⟩
  have all : ∀ D : Finset (Set X), (∀ W ∈ D, W ∈ C) →
      ∃ A ∈ M, A ⊆ V ∧ ∀ W ∈ D, A ∩ W ∈ T := by
    classical
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨V, hV, subset_rfl, by simp⟩
    | insert W D _ ih =>
      intro h
      obtain ⟨A, hA, hAV, hAT⟩ := ih (fun Z hZ => h Z (Finset.mem_insert_of_mem hZ))
      have hW : W ∈ C := h W (Finset.mem_insert_self _ _)
      obtain ⟨B, hB, hBT⟩ := step W hW
      refine ⟨A ∩ B, g.cap A hA B hB, Set.inter_subset_left.trans hAV, ?_⟩
      intro Z hZ
      have hZa : Z ∈ G.adm := G.cov_sub _ _ hC (h Z hZ)
      have hABZ : A ∩ B ∩ Z ∈ G.adm :=
        G.inter_mem _ _ (g.sub (g.cap A hA B hB)) hZa
      rcases Finset.mem_insert.1 hZ with e | hZD
      · subst e
        exact hT.2.1 _ hBT _ hABZ (Set.inter_subset_inter_left _ Set.inter_subset_right)
      · exact hT.2.1 _ (hAT Z hZD) _ hABZ (Set.inter_subset_inter_left _ Set.inter_subset_left)
  obtain ⟨A, hA, hAV, hAT⟩ := all (hfin V C hC).toFinset
    (fun W h => (Set.Finite.mem_toFinset _).1 h)
  have hAmem : A ∈ T := by
    refine hT.2.2 A _ (G.cov_pullback V A C hC (g.sub hA) hAV) ?_
    rintro _ ⟨W, hW, rfl⟩
    exact hAT W ((Set.Finite.mem_toFinset _).2 hW)
  exact Set.disjoint_left.1 g.dis hA hAmem
