import OMAStatements.S_mo_454325
import Mathlib

/-!
Pick U₀ ∈ S \ T. By Zorn, take a maximal set F of admissible opens that is upward closed,
closed under ∩, contains U₀ and misses T. F is cover-prime: otherwise for each W in a (finite)
covering C of U ∈ F, enlarging F by W must hit T, giving A_W ∈ F with A_W ∩ W ∈ T; intersecting
finitely many A_W gives B ∈ F, B ⊆ U, whose pulled-back covering lies in T, so B ∈ T.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨hS1, -, -⟩ := hS
  obtain ⟨-, hT2, hT3⟩ := hT
  obtain ⟨U₀, hU₀S, hU₀T⟩ := Set.not_subset.mp hST
  have hU₀ : U₀ ∈ G.adm := hS1 hU₀S
  let P : Set (Set (Set X)) := {F | F ⊆ G.adm ∧ (∀ U ∈ F, ∀ W ∈ G.adm, U ⊆ W → W ∈ F) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧ U₀ ∈ F ∧ ∀ W ∈ F, W ∉ T}
  have hF₀ : {W | W ∈ G.adm ∧ U₀ ⊆ W} ∈ P := by
    refine ⟨fun W hW => hW.1, fun U hU W hW hUW => ⟨hW, hU.2.trans hUW⟩,
      fun U hU V hV => ⟨G.inter_mem U V hU.1 hV.1, Set.subset_inter hU.2 hV.2⟩,
      ⟨hU₀, Set.Subset.rfl⟩, fun W hW hWT => hU₀T (hT2 W hWT U₀ hU₀ hW.2)⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hc hne
    obtain ⟨F₁, hF₁⟩ := hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro W ⟨F, hF, hW⟩
      exact (hcP hF).1 hW
    · rintro U ⟨F, hF, hU⟩ W hW hUW
      exact ⟨F, hF, (hcP hF).2.1 U hU W hW hUW⟩
    · rintro U ⟨F, hF, hU⟩ V ⟨F', hF', hV⟩
      rcases hc.total hF hF' with h | h
      · exact ⟨F', hF', (hcP hF').2.2.1 U (h hU) V hV⟩
      · exact ⟨F, hF, (hcP hF).2.2.1 U hU V (h hV)⟩
    · exact ⟨F₁, hF₁, (hcP hF₁).2.2.2.1⟩
    · rintro W ⟨F, hF, hW⟩
      exact (hcP hF).2.2.2.2 W hW
  obtain ⟨F, -, hFmax⟩ := zorn_subset_nonempty P hchain _ hF₀
  obtain ⟨hFadm, hFup, hFint, hU₀F, hFT⟩ := hFmax.1
  have hprime : ∀ U C, U ∈ F → G.cov U C → ∃ W ∈ C, W ∈ F := by
    intro U C hUF hcov
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hCadm := G.cov_sub U C hcov
    have hA : ∀ W ∈ C, ∃ A ∈ F, A ∩ W ∈ T := by
      intro W hWC
      have hW := hCadm hWC
      by_contra hnot
      simp only [not_exists, not_and] at hnot
      have hFW : {V | V ∈ G.adm ∧ ∃ A ∈ F, A ∩ W ⊆ V} ∈ P := by
        refine ⟨fun V hV => hV.1, ?_, ?_, ⟨hU₀, U₀, hU₀F, Set.inter_subset_left⟩, ?_⟩
        · rintro V ⟨-, A, hA, hAV⟩ V' hV' hVV'
          exact ⟨hV', A, hA, hAV.trans hVV'⟩
        · rintro V ⟨hV, A, hA, hAV⟩ V' ⟨hV', A', hA', hAV'⟩
          refine ⟨G.inter_mem V V' hV hV', A ∩ A', hFint A hA A' hA', ?_⟩
          intro x hx
          exact ⟨hAV ⟨hx.1.1, hx.2⟩, hAV' ⟨hx.1.2, hx.2⟩⟩
        · rintro V ⟨-, A, hA, hAV⟩ hVT
          exact hnot A hA (hT2 V hVT (A ∩ W) (G.inter_mem A W (hFadm hA) hW) hAV)
      have hsub : F ⊆ {V | V ∈ G.adm ∧ ∃ A ∈ F, A ∩ W ⊆ V} :=
        fun V hV => ⟨hFadm hV, V, hV, Set.inter_subset_left⟩
      have hle : {V | V ∈ G.adm ∧ ∃ A ∈ F, A ∩ W ⊆ V} ⊆ F := hFmax.2 hFW hsub
      exact hno W hWC (hle ⟨hW, U, hUF, Set.inter_subset_right⟩)
    have hB : ∀ C' : Set (Set X), C'.Finite → C' ⊆ C →
        ∃ B ∈ F, B ⊆ U ∧ ∀ W ∈ C', B ∩ W ∈ T := by
      intro C' hC'
      refine Set.Finite.induction_on
        (motive := fun C' _ => C' ⊆ C → ∃ B ∈ F, B ⊆ U ∧ ∀ W ∈ C', B ∩ W ∈ T) C' hC' ?_ ?_
      · intro _
        exact ⟨U, hUF, Set.Subset.rfl, fun W hW => (Set.notMem_empty W hW).elim⟩
      · intro a s _ _ ih hsub
        obtain ⟨B, hBF, hBU, hBs⟩ := ih ((Set.subset_insert a s).trans hsub)
        obtain ⟨A, hAF, hAT⟩ := hA a (hsub (Set.mem_insert a s))
        have hBA : B ∩ A ∈ F := hFint B hBF A hAF
        refine ⟨B ∩ A, hBA, Set.inter_subset_left.trans hBU, ?_⟩
        rintro W (rfl | hW)
        · exact hT2 (A ∩ W) hAT ((B ∩ A) ∩ W)
            (G.inter_mem _ _ (hFadm hBA) (hCadm (hsub (Set.mem_insert _ s))))
            (fun x hx => ⟨hx.1.2, hx.2⟩)
        · exact hT2 (B ∩ W) (hBs W hW) ((B ∩ A) ∩ W)
            (G.inter_mem _ _ (hFadm hBA) (hCadm (hsub (Set.mem_insert_of_mem a hW))))
            (fun x hx => ⟨hx.1.1, hx.2⟩)
    obtain ⟨B, hBF, hBU, hBT⟩ := hB C (hfin U C hcov) Set.Subset.rfl
    have hcovB := G.cov_pullback U B C hcov (hFadm hBF) hBU
    have hBT' : B ∈ T := hT3 B _ hcovB (by
      rintro _ ⟨W, hW, rfl⟩
      exact hBT W hW)
    exact hFT B hBF hBT'
  exact ⟨F, ⟨hFadm, ⟨U₀, hU₀F⟩, hFup, hFint, hprime⟩, ⟨U₀, hU₀S, hU₀F⟩,
    Set.disjoint_left.mpr fun W hWF hWT => hFT W hWF hWT⟩
