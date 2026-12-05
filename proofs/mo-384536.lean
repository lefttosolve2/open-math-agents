import OMAStatements.S_mo_384536

open MeasureTheory Set OMA.S_mo_384536
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  intro D P M F
  constructor
  · intro hAll
    have hPlus δ (hδ : 0 < δ) :
        (∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ) ↔ (⨆ x, D x) ≤ δ := by
      constructor
      · intro h
        apply iSup_le
        intro x
        obtain ⟨K, hK, hf, hg, hμ⟩ := hAll δ hδ
        have hInsert : Good μ f g δ (insert x K) := by
          rw [← singleton_union]
          exact ⟨isCompact_singleton.union hK,
            ContinuousOn.union_of_isClosed (continuousOn_singleton f x) hf isClosed_singleton hK.isClosed,
            ContinuousOn.union_of_isClosed (continuousOn_singleton g x) hg isClosed_singleton hK.isClosed,
            (measure_mono (compl_subset_compl.2 subset_union_right)).trans_lt hμ⟩
        exact h _ hInsert x (mem_insert _ _)
      · intro h K _ x _
        exact (le_iSup D x).trans h
    refine ⟨?_, ?_⟩
    · apply le_antisymm
      · apply le_of_forall_gt_imp_ge_of_dense
        intro δ hδ
        have hp : 0 < δ := lt_of_le_of_lt zero_le hδ
        exact sInf_le ⟨hp, (hPlus δ hp).2 hδ.le⟩
      · exact le_sInf fun δ hδ => (hPlus δ hδ.1).1 hδ.2
    · apply le_antisymm
      · apply le_sInf
        intro δ hδ
        obtain ⟨hδ, hTail⟩ := hδ
        apply le_of_forall_gt_imp_ge_of_dense
        intro ε hδε
        obtain ⟨tail', hTail', η, hη, hsum⟩ := ENNReal.exists_add_lt_of_add_lt
          (show μ {x | δ < D x} + 0 < ε by simpa using hTail.trans hδε)
        obtain ⟨K, hK, hf, hg, hKμ⟩ := hAll η hη
        let L := {x ∈ K | D x ≤ δ}
        have hL : IsCompact L := by
          have hc : ContinuousOn D K := continuous_edist.comp_continuousOn (hf.prodMk hg)
          let L' : Set K := {x | D x ≤ δ}
          have hClosed : IsClosed L' :=
            isClosed_le (continuousOn_iff_continuous_domRestrict.1 hc) continuous_const
          let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
          convert hClosed.isCompact.image continuous_subtype_val using 1
          ext x
          simp [L, L', and_comm]
        have hμ : μ Lᶜ < ε := by
          have he : Lᶜ = {x | δ < D x} ∪ Kᶜ := by
            ext x
            by_cases h : x ∈ K <;> simp [L, h, not_le]
          rw [he]
          exact (measure_union_le _ _).trans_lt ((add_le_add hTail'.le hKμ.le).trans_lt hsum)
        have hGood : Good μ f g ε L :=
          ⟨hL, hf.mono (fun _ hx => hx.1), hg.mono (fun _ hx => hx.1), hμ⟩
        apply sInf_le
        exact ⟨hδ.trans hδε, L, hGood, fun _ hx => hx.2.trans hδε.le⟩
      · apply le_sInf
        rintro δ ⟨hδ, K, hK, hDist⟩
        apply sInf_le
        exact ⟨hδ, (measure_mono (fun x hx hMem => (not_lt_of_ge (hDist x hMem)) hx)).trans_lt hK.2.2.2⟩
  · intro δ hδ hNone
    refine ⟨le_antisymm ?_ bot_le, ?_⟩
    · apply le_of_forall_gt_imp_ge_of_dense
      intro ε hε
      obtain ⟨η, hη, hηmin⟩ := exists_between (lt_min hε hδ)
      have hηδ : η ≤ δ := (hηmin.trans_le (min_le_right _ _)).le
      have hp : P ≤ η := by
        apply sInf_le
        exact ⟨hη, fun K hK => False.elim (hNone
          ⟨K, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.trans_le hηδ⟩)⟩
      exact hp.trans (hηmin.trans_le (min_le_left _ _)).le
    · apply le_sInf
      rintro ε ⟨_, K, hK, _⟩
      by_contra! hεδ
      exact hNone ⟨K, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.trans hεδ⟩
