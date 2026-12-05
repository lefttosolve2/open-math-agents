import OMAStatements.S_mo_454325
import Mathlib

namespace OMA.S_mo_454325

/-- For a closed sieve `M` and an admissible `V`, the set of admissible `W` with `W ∩ V ∈ M`
is again a closed sieve, and it contains `M`. -/
lemma closedSieve_restrict {X : Type} (G : GTop X) (M : Set (Set X)) (hM : G.IsClosedSieve M)
    (V : Set X) (hV : V ∈ G.adm) :
    G.IsClosedSieve {W | W ∈ G.adm ∧ W ∩ V ∈ M} ∧ M ⊆ {W | W ∈ G.adm ∧ W ∩ V ∈ M} := by
  obtain ⟨hMadm, hMdown, hMcov⟩ := hM
  refine ⟨⟨fun W hW => hW.1, ?_, ?_⟩, ?_⟩
  · intro U hU W hW hWU
    exact ⟨hW, hMdown (U ∩ V) hU.2 (W ∩ V) (G.inter_mem W V hW hV)
      (fun x hx => ⟨hWU hx.1, hx.2⟩)⟩
  · intro U C hcov hC
    have hUadm : U ∈ G.adm := G.cov_mem U C hcov
    have hUV : U ∩ V ∈ G.adm := G.inter_mem U V hUadm hV
    refine ⟨hUadm, ?_⟩
    have hcov' := G.cov_pullback U (U ∩ V) C hcov hUV Set.inter_subset_left
    apply hMcov (U ∩ V) _ hcov'
    rintro _ ⟨W', hW', rfl⟩
    have hW'C := hC hW'
    exact hMdown (W' ∩ V) hW'C.2 ((U ∩ V) ∩ W') (G.inter_mem _ _ hUV hW'C.1)
      (fun x hx => ⟨hx.2, hx.1.2⟩)
  · intro W hW
    have hWadm := hMadm hW
    exact ⟨hWadm, hMdown W hW (W ∩ V) (G.inter_mem W V hWadm hV) Set.inter_subset_left⟩

end OMA.S_mo_454325

theorem OMA.solution : type_of% @OMA.S_mo_454325.main := by
  intro X G hfin S T hS hT hST
  obtain ⟨U₀, hU₀S, hU₀T⟩ := Set.not_subset.mp hST
  have hU₀adm : U₀ ∈ G.adm := hS.1 hU₀S
  -- Zorn: a closed sieve containing `T`, maximal among those avoiding `U₀`.
  have hchain : ∀ c ⊆ {M : Set (Set X) | G.IsClosedSieve M ∧ T ⊆ M ∧ U₀ ∉ M},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {M : Set (Set X) | G.IsClosedSieve M ∧ T ⊆ M ∧ U₀ ∉ M}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro U ⟨m, hm, hUm⟩
      exact (hc hm).1.1 hUm
    · rintro U ⟨m, hm, hUm⟩ W hW hWU
      exact ⟨m, hm, (hc hm).1.2.1 U hUm W hW hWU⟩
    · intro U C hcov hC
      obtain ⟨m, hm, hCm⟩ := hch.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
        (hfin U C hcov) hC
      exact ⟨m, hm, (hc hm).1.2.2 U C hcov hCm⟩
    · obtain ⟨m, hm⟩ := hne
      exact (hc hm).2.1.trans (Set.subset_sUnion_of_mem hm)
    · rintro ⟨m, hm, hUm⟩
      exact (hc hm).2.2 hUm
  obtain ⟨M, hTM, hmax⟩ := zorn_subset_nonempty _ hchain T ⟨hT, subset_rfl, hU₀T⟩
  obtain ⟨hMcs, -, hU₀M⟩ := hmax.prop
  have hMdown := hMcs.2.1
  have hMcov := hMcs.2.2
  -- If `U ∩ V ∈ M` with `U ∉ M`, then maximality forces `U₀ ∩ V ∈ M`.
  have key : ∀ U V, U ∈ G.adm → V ∈ G.adm → U ∩ V ∈ M → U ∉ M → U₀ ∩ V ∈ M := by
    intro U V hU hV hUV hUM
    obtain ⟨hcs, hsub⟩ := OMA.S_mo_454325.closedSieve_restrict G M hMcs V hV
    by_contra hcon
    have hle := hmax.le_of_ge (y := {W | W ∈ G.adm ∧ W ∩ V ∈ M})
      ⟨hcs, hTM.trans hsub, fun h => hcon h.2⟩ hsub
    exact hUM (hle ⟨hU, hUV⟩)
  refine ⟨G.adm \ M, ⟨Set.diff_subset, ⟨U₀, hU₀adm, hU₀M⟩, ?_, ?_, ?_⟩,
    ⟨U₀, hU₀S, hU₀adm, hU₀M⟩, ?_⟩
  · rintro U ⟨hU, hUM⟩ W hW hUW
    exact ⟨hW, fun hWM => hUM (hMdown W hWM U hU hUW)⟩
  · rintro U ⟨hU, hUM⟩ V ⟨hV, hVM⟩
    refine ⟨G.inter_mem U V hU hV, fun hUVM => ?_⟩
    have h1 : U₀ ∩ V ∈ M := key U V hU hV hUVM hUM
    have h2 : U₀ ∩ U₀ ∈ M := key V U₀ hV hU₀adm (by rwa [Set.inter_comm]) hVM
    rw [Set.inter_self] at h2
    exact hU₀M h2
  · rintro U C ⟨hU, hUM⟩ hcov
    by_contra hcon
    apply hUM
    apply hMcov U C hcov
    intro W hW
    by_contra hWM
    exact hcon ⟨W, hW, G.cov_sub U C hcov hW, hWM⟩
  · rw [Set.disjoint_left]
    rintro W ⟨-, hWM⟩ hWT
    exact hWM (hTM hWT)
