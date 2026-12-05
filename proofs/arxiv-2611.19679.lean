import OMAStatements.S_arxiv_2611_19679

open OMA.S_arxiv_2611_19679

private lemma ttc_eq {Z T s x c} (hc : firstContact Z T s x c) :
    ttc Z T s x = c - s := by
  unfold ttc
  have hleast : IsLeast
      (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
    refine ⟨Set.mem_insert_of_mem _ ⟨hc.1.1.1, hc.1.1.2, hc.2.2⟩, ?_⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hc.2.1.le
    · exact hc.1.2 ⟨hr.1, hr.2.1⟩
  rw [hleast.csInf_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hinit hflow hcont s x ⟨hs, hsT, hx, c, hc⟩ k hk hkc
  rw [ttc_eq hc] at hkc ⊢
  have hsr : s ≤ s + k := by linarith
  have hrc : s + k < c := by linarith
  have hst : s ∈ Set.Icc 0 (T + 1) := ⟨hs, by linarith⟩
  have hrt : s + k ∈ Set.Icc 0 (T + 1) := ⟨hs.trans hsr, by linarith [hc.2.1]⟩
  have hct : c ∈ Set.Icc 0 (T + 1) := ⟨hs.trans hc.1.1.1.1, by linarith [hc.2.1]⟩
  have hgap : 0 < (Z s x (s + k)).1 := by
    by_contra! h
    have hstart : 0 < (Z s x s).1 := by simpa only [hinit s hst x] using hx
    have hcontinuous := (hcont s hst x).mono (Set.Icc_subset_Icc hst.1 hrt.2)
    obtain ⟨r, hr, hz⟩ :=
      intermediate_value_Icc' hsr hcontinuous (show 0 ∈ Set.Icc _ _ from ⟨h, hstart.le⟩)
    have hle : c ≤ r := hc.1.2 ⟨⟨hr.1, by linarith [hr.2, hc.2.1]⟩, hz⟩
    linarith [hr.2]
  have hnew : firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨⟨hrc.le, hc.2.1.le⟩, ?_⟩, ?_⟩, hc.2.1, ?_⟩
    · rw [hflow s hst x (s + k) hrt c hct]
      exact hc.1.1.2
    · intro u hu
      have hut : u ∈ Set.Icc 0 (T + 1) := ⟨hrt.1.trans hu.1.1, by linarith [hu.1.2]⟩
      exact hc.1.2 ⟨⟨hsr.trans hu.1.1, hu.1.2⟩,
        (congrArg Prod.fst (hflow s hst x (s + k) hrt u hut)).symm.trans hu.2⟩
    · rw [hflow s hst x (s + k) hrt c hct]
      exact hc.2.2
  refine ⟨⟨hrt.1, hrc.trans hc.2.1, hgap, c, hnew⟩, ?_⟩
  rw [ttc_eq hnew]
  ring
