import OMAStatements.S_mo_447034
import Mathlib
open OMA.S_mo_447034 Cardinal
theorem OMA.solution : type_of% @OMA.S_mo_447034.main := by
  intro B I K _ _ hi hk
  constructor
  · intro hb a ha p hp
    obtain ⟨Y, hY⟩ : ∃ Y : {s : Set K // #s = #I}, ¬Disjoint p (⨅ i, ⨆ k : Y.1, a i k) := by
      by_contra! hn; exact hp (disjoint_top.1 (hb a ha ▸ disjoint_iSup_iff.2 hn))
    refine ⟨_, fun h => hY (disjoint_iff.2 h), inf_le_left, (mk_le_mk_of_subset ?_).trans_eq Y.2⟩
    rintro k ⟨i, hik⟩
    by_contra hn
    exact hik (Disjoint.mono_left (inf_le_right.trans (iInf_le _ i)) (disjoint_iSup_iff.2 fun l : Y.1 => (ha i).2 fun h : k = l => hn (h ▸ l.2)).symm)
  · intro hc a ha
    rw [← compl_eq_bot]
    by_contra h
    obtain ⟨q, hq, hqp, hs⟩ := hc a ha _ h
    obtain ⟨T, hT⟩ := le_mk_iff_exists_set.1 hk
    refine hq (disjoint_self.1 ((disjoint_compl_right.mono_right hqp).mono_left ?_))
    refine le_iSup_of_le ⟨{k | ∃ i, ¬Disjoint q (a i k)} ∪ T, le_antisymm ((mk_union_le _ T).trans ((add_le_add hs hT.le).trans (add_eq_self hi).le)) (hT ▸ mk_le_mk_of_subset Set.subset_union_right)⟩ (le_iInf fun i => ?_)
    have := inf_iSup_eq q (a i)
    rw [(ha i).1, inf_top_eq] at this
    refine this.trans_le (iSup_le fun k => ?_)
    by_cases h : Disjoint q (a i k)
    · simp [h.eq_bot]
    · exact inf_le_right.trans (le_iSup_of_le ⟨k, .inl ⟨i, h⟩⟩ le_rfl)
