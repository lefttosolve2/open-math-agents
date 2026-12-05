import OMAStatements.S_mo_163875
import Mathlib

/-!
Cycle 1 → 2 → 3 → 4 → 5 → 1. For 4 → 5: every open ultrafilter is the neighbourhood
filter of a point; there are finitely many open ultrafilters (otherwise the open filter of
sets missing only finitely many ultrafilters extends to an ultrafilter giving a
contradiction), and one chosen point per ultrafilter gives a finite dense set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_163875.main := by
  intro X _
  classical
  tfae_have 1 → 2 := by
    intro h1 𝒰 hU hfip
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨𝒟, h𝒟, hfin, hcov⟩ := h1 (compl '' 𝒰)
      (by rintro C ⟨U, hU', rfl⟩; exact (hU U hU').isClosed_compl)
      (by
        refine Set.eq_univ_of_forall fun x => ?_
        by_contra hx
        have hmem : x ∈ ⋂₀ 𝒰 := by
          refine Set.mem_sInter.2 fun U hU' => ?_
          by_contra hxU
          exact hx (Set.mem_sUnion.2 ⟨Uᶜ, Set.mem_image_of_mem _ hU', hxU⟩)
        rw [hne] at hmem
        exact hmem)
    have hV : compl '' 𝒟 ⊆ 𝒰 := by
      rintro V ⟨D, hD, rfl⟩
      obtain ⟨U, hU', rfl⟩ := h𝒟 hD
      rw [compl_compl]
      exact hU'
    obtain ⟨x, hx⟩ := hfip _ hV (hfin.image _)
    have hxD : x ∈ ⋃₀ 𝒟 := by rw [hcov]; exact Set.mem_univ x
    obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.1 hxD
    exact Set.mem_sInter.1 hx Dᶜ (Set.mem_image_of_mem _ hD) hxD
  tfae_have 2 → 3 := by
    intro h2 F hF
    obtain ⟨hFo, ⟨U0, hU0⟩, hFe, hFi, _⟩ := hF
    refine h2 F hFo ?_
    intro 𝒱 h𝒱 hfin
    have key : ∀ 𝒲 : Set (Set X), 𝒲.Finite → 𝒲 ⊆ F → ∃ U ∈ F, U ⊆ ⋂₀ 𝒲 := by
      intro 𝒲 hW
      induction 𝒲, hW using Set.Finite.induction_on with
      | empty => intro _; exact ⟨U0, hU0, by simp⟩
      | @insert a s _ _ ih =>
        intro hsub
        obtain ⟨U, hU, hUs⟩ := ih (fun t ht => hsub (Set.mem_insert_of_mem _ ht))
        refine ⟨a ∩ U, hFi a (hsub (Set.mem_insert _ _)) U hU, ?_⟩
        rw [Set.sInter_insert]
        exact fun y hy => ⟨hy.1, hUs hy.2⟩
    obtain ⟨U, hU, hUs⟩ := key 𝒱 hfin h𝒱
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 (fun h => hFe (h ▸ hU))
    exact ⟨y, hUs hy⟩
  tfae_have 3 → 4 := by
    intro h3 F hF
    exact h3 F hF.1
  tfae_have 4 → 5 := by
    intro h4
    have hZ : ∀ G : Set (Set X), OMA.S_mo_163875.IsOpenFilter G →
        ∃ F, G ⊆ F ∧ OMA.S_mo_163875.IsOpenUltrafilter F := by
      intro G hG
      suffices H : ∀ c ⊆ {F : Set (Set X) | OMA.S_mo_163875.IsOpenFilter F},
          IsChain (· ⊆ ·) c → c.Nonempty →
          ∃ ub ∈ {F : Set (Set X) | OMA.S_mo_163875.IsOpenFilter F}, ∀ s ∈ c, s ⊆ ub by
        obtain ⟨m, hGm, hm⟩ := zorn_subset_nonempty
          {F : Set (Set X) | OMA.S_mo_163875.IsOpenFilter F} H G hG
        exact ⟨m, hGm, hm.1, fun G' hG' hmG' => Set.Subset.antisymm (hm.2 hG' hmG') hmG'⟩
      · intro c hcS hc hcne
        have hS : ∀ {F}, F ∈ c → OMA.S_mo_163875.IsOpenFilter F := fun h => hcS h
        refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
        obtain ⟨F0, hF0⟩ := hcne
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro U hU
          obtain ⟨F, hF, hUF⟩ := Set.mem_sUnion.1 hU
          exact (hS hF).1 U hUF
        · obtain ⟨U, hU⟩ := (hS hF0).2.1
          exact ⟨U, Set.mem_sUnion.2 ⟨F0, hF0, hU⟩⟩
        · intro he
          obtain ⟨F, hF, heF⟩ := Set.mem_sUnion.1 he
          exact (hS hF).2.2.1 heF
        · intro U hU V hV
          obtain ⟨F1, hF1, hUF⟩ := Set.mem_sUnion.1 hU
          obtain ⟨F2, hF2, hVF⟩ := Set.mem_sUnion.1 hV
          rcases hc.total hF1 hF2 with h | h
          · exact Set.mem_sUnion.2 ⟨F2, hF2, (hS hF2).2.2.2.1 U (h hUF) V hVF⟩
          · exact Set.mem_sUnion.2 ⟨F1, hF1, (hS hF1).2.2.2.1 U hUF V (h hVF)⟩
        · intro U hU V hVo hUV
          obtain ⟨F, hF, hUF⟩ := Set.mem_sUnion.1 hU
          exact Set.mem_sUnion.2 ⟨F, hF, (hS hF).2.2.2.2 U hUF V hVo hUV⟩
    have hN : ∀ x : X, OMA.S_mo_163875.IsOpenFilter {U : Set X | IsOpen U ∧ x ∈ U} := by
      intro x
      exact ⟨fun U hU => hU.1, ⟨Set.univ, isOpen_univ, Set.mem_univ x⟩, fun h => h.2,
        fun U hU V hV => ⟨hU.1.inter hV.1, hU.2, hV.2⟩, fun U hU V hVo hUV => ⟨hVo, hUV hU.2⟩⟩
    have hpt : ∀ F, OMA.S_mo_163875.IsOpenUltrafilter F →
        ∃ x, F = {U : Set X | IsOpen U ∧ x ∈ U} := by
      intro F hF
      obtain ⟨x, hx⟩ := h4 F hF
      exact ⟨x, (hF.2 _ (hN x) (fun U hU => ⟨hF.1.1 U hU, Set.mem_sInter.1 hx U hU⟩)).symm⟩
    have huniv : ∀ F : Set (Set X), OMA.S_mo_163875.IsOpenFilter F → Set.univ ∈ F := by
      intro F hF
      obtain ⟨U, hU⟩ := hF.2.1
      exact hF.2.2.2.2 U hU Set.univ isOpen_univ (Set.subset_univ U)
    have hfin : {F : Set (Set X) | OMA.S_mo_163875.IsOpenUltrafilter F}.Finite := by
      by_contra hinf
      let G : Set (Set X) := {V | IsOpen V ∧
        {F : Set (Set X) | OMA.S_mo_163875.IsOpenUltrafilter F ∧ V ∉ F}.Finite}
      have hG : OMA.S_mo_163875.IsOpenFilter G := by
        refine ⟨fun U hU => hU.1,
          ⟨Set.univ, isOpen_univ, Set.finite_empty.subset (fun F hF => hF.2 (huniv F hF.1.1))⟩,
          fun h => hinf (h.2.subset (fun F hF => ⟨hF, fun he => hF.1.2.2.1 he⟩)),
          fun U hU V hV => ⟨hU.1.inter hV.1, (hU.2.union hV.2).subset ?_⟩,
          fun U hU V hVo hUV => ⟨hVo, hU.2.subset
            (fun F hF => ⟨hF.1, fun hUF => hF.2 (hF.1.1.2.2.2.2 U hUF V hVo hUV)⟩)⟩⟩
        intro F hF
        by_cases hUF : U ∈ F
        · by_cases hVF : V ∈ F
          · exact absurd (hF.1.1.2.2.2.1 U hUF V hVF) hF.2
          · exact Or.inr ⟨hF.1, hVF⟩
        · exact Or.inl ⟨hF.1, hUF⟩
      obtain ⟨F0, hGF0, hF0⟩ := hZ G hG
      obtain ⟨x0, hx0⟩ := hpt F0 hF0
      have hVo : IsOpen (closure {x0})ᶜ := isClosed_closure.isOpen_compl
      have hVG : (closure {x0})ᶜ ∈ G := by
        refine ⟨hVo, (Set.finite_singleton F0).subset ?_⟩
        intro F hF
        obtain ⟨hFu, hVF⟩ := hF
        by_contra hne
        apply hVF
        obtain ⟨x, hx⟩ := hpt F hFu
        have hnot : ¬ F ⊆ F0 := fun hsub => hne (hFu.2 F0 hF0.1 hsub).symm
        obtain ⟨W, hWF, hWF0⟩ := Set.not_subset.1 hnot
        rw [hx] at hWF
        rw [hx0] at hWF0
        have hx0W : x0 ∉ W := fun h => hWF0 ⟨hWF.1, h⟩
        have hxV : x ∉ closure {x0} := by
          intro hcl
          obtain ⟨y, hyW, hy⟩ := (mem_closure_iff.1 hcl) W hWF.1 hWF.2
          rw [Set.mem_singleton_iff] at hy
          exact hx0W (hy ▸ hyW)
        rw [hx]
        exact ⟨hVo, hxV⟩
      have hmem := hGF0 hVG
      rw [hx0] at hmem
      exact hmem.2 (subset_closure (Set.mem_singleton x0))
    have hpt' : ∀ F : ↥{F : Set (Set X) | OMA.S_mo_163875.IsOpenUltrafilter F},
        ∃ x, F.1 = {U : Set X | IsOpen U ∧ x ∈ U} := fun F => hpt F.1 F.2
    choose p hp using hpt'
    have := hfin.to_subtype
    refine ⟨Set.range p, Set.finite_range p, ?_⟩
    rw [dense_iff_inter_open]
    intro V hVo hVne
    have hGV : OMA.S_mo_163875.IsOpenFilter {U : Set X | IsOpen U ∧ V ⊆ U} := by
      refine ⟨fun U hU => hU.1, ⟨V, hVo, le_rfl⟩, fun h => ?_,
        fun U hU W hW => ⟨hU.1.inter hW.1, Set.subset_inter hU.2 hW.2⟩,
        fun U hU W hWo hUW => ⟨hWo, hU.2.trans hUW⟩⟩
      obtain ⟨y, hy⟩ := hVne
      exact h.2 hy
    obtain ⟨F, hVF, hF⟩ := hZ _ hGV
    have hmem : V ∈ {U : Set X | IsOpen U ∧ p ⟨F, hF⟩ ∈ U} := by
      rw [← hp ⟨F, hF⟩]
      exact hVF ⟨hVo, le_rfl⟩
    exact ⟨p ⟨F, hF⟩, hmem.2, Set.mem_range_self _⟩
  tfae_have 5 → 1 := by
    rintro ⟨S, hSf, hSd⟩ 𝒞 hC hcov
    have hex : ∀ x : X, ∃ C ∈ 𝒞, x ∈ C := fun x =>
      Set.mem_sUnion.1 (show x ∈ ⋃₀ 𝒞 by rw [hcov]; exact Set.mem_univ x)
    choose C hC𝒞 hxC using hex
    refine ⟨C '' S, ?_, hSf.image C, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact hC𝒞 x
    · have hcl : IsClosed (⋃ i ∈ S, C i) :=
        hSf.isClosed_biUnion (fun i _ => hC (C i) (hC𝒞 i))
      have hsub : closure S ⊆ ⋃ i ∈ S, C i :=
        closure_minimal (fun x hx => Set.mem_biUnion hx (hxC x)) hcl
      rw [hSd.closure_eq] at hsub
      refine Set.eq_univ_of_forall fun y => ?_
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (hsub (Set.mem_univ y))
      exact Set.mem_sUnion.2 ⟨C i, Set.mem_image_of_mem C hi, hyi⟩
  tfae_finish
