import OMAStatements.S_arxiv_1911_12994

-- First-zero abstraction of Corollary 3.2 of Beschastnyi, Boscain and Sigalotti.
-- Statement by @unbowedgod; Lean proof by @my-other-github-account (Apache-2.0).
open scoped NNReal ENNReal
open OMA.S_arxiv_1911_12994

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  let U : Set (M × ℝ≥0) := {p | J p ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hJ continuous_const
  have lower (x : M) (b : ℝ≥0) (hn : ∀ t < b, J (x,t) ≠ 0) : (b : ℝ≥0∞) ≤ firstZero J x := by
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.coe_le_coe.mpr (le_of_not_gt (fun h => hn t h ht))
  have compactBound (K : Set M) (hK : IsCompact K) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ x ∈ K, (ε : ℝ≥0∞) ≤ firstZero J x := by
    have sub : K ×ˢ ({0} : Set ℝ≥0) ⊆ U := by
      rintro ⟨x,t⟩ ⟨_, ht⟩
      obtain rfl : t = 0 := ht
      exact (h0 x).trans_ne one_ne_zero
    obtain ⟨u,v,_,hv,hKu,hv0,huv⟩ := generalized_tube_lemma hK isCompact_singleton hU sub
    obtain ⟨e,he,hsub⟩ := exists_Ico_subset_of_mem_nhds (hv.mem_nhds (hv0 (Set.mem_singleton 0))) (Set.nonempty_Ioi : (Set.Ioi (0 : ℝ≥0)).Nonempty)
    exact ⟨e,he,fun x hx => lower x e (fun t ht => huv ⟨hKu hx, hsub ⟨zero_le, ht⟩⟩)⟩
  refine ⟨?_, ?_, compactBound⟩
  · intro x
    obtain ⟨e,he,h⟩ := compactBound {x} isCompact_singleton
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr he) (h x (Set.mem_singleton x))
  · intro x a ha
    obtain ⟨c,hac,hcx⟩ := exists_between ha
    lift c to ℝ≥0 using (ne_top_of_lt hcx)
    have sub : ({x} : Set M) ×ˢ Set.Icc 0 c ⊆ U := by
      rintro ⟨y,t⟩ ⟨hy, ht⟩ hz
      have heq : y = x := hy
      subst y
      have hh : firstZero J x ≤ (t : ℝ≥0∞) := sInf_le ⟨t,hz,rfl⟩
      exact (not_le_of_gt hcx) (hh.trans (ENNReal.coe_le_coe.mpr ht.2))
    obtain ⟨u,v,hu,_,hxu,hcv,huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU sub
    filter_upwards [hu.mem_nhds (hxu (Set.mem_singleton x))] with y hy
    exact hac.trans_le (lower y c (fun t ht => huv ⟨hy,hcv ⟨zero_le, ht.le⟩⟩))
