import OMAStatements.S_arxiv_2611_19679

open Set OMA.S_arxiv_2611_19679

namespace OMA.X_arxiv_2611_19679

private theorem ttc_eq {Z : Prediction} {T s : ℝ} {x : State} {c : ℝ}
    (hc : firstContact Z T s x c) : ttc Z T s x = c-s := by
  rcases hc with ⟨hc,ht,hv⟩
  let S := insert T {r | r ∈ Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}
  have hs : IsLeast S c := by
    refine ⟨mem_insert_of_mem _ ⟨hc.1.1,hc.1.2,hv⟩, fun r hr => ?_⟩
    rcases mem_insert_iff.mp hr with rfl | hr
    · exact ht.le
    · exact hc.2 ⟨hr.1,hr.2.1⟩
  change sInf S - s = _
  rw [hs.csInf_eq]

end OMA.X_arxiv_2611_19679

open OMA.X_arxiv_2611_19679

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hinit hcomp hcont s x ⟨hs,hsT,hx,c,hc⟩ k hk hkt
  have hkc : s+k < c := by rw [ttc_eq hc] at hkt; linarith
  have hsk : s ≤ s+k := by linarith
  have hs' : s ∈ Icc 0 (T+1) := ⟨hs, by linarith⟩
  have hv : s+k ∈ Icc 0 (T+1) := ⟨hs.trans hsk, by linarith [hc.2.1]⟩
  have hpath {r : ℝ} (hr : r ∈ Icc (s+k) T) : Z (s+k) (Z s x (s+k)) r = Z s x r :=
    hcomp s hs' x (s+k) hv r ⟨hv.1.trans hr.1, by linarith [hr.2]⟩
  have hy : 0 < (Z s x (s+k)).1 := by
    by_contra! h
    have hx' : 0 < (Z s x s).1 := by rw [hinit s hs' x]; exact hx
    have hh : 0 ∈ Icc (Z s x (s+k)).1 (Z s x s).1 := ⟨h,hx'.le⟩
    obtain ⟨r,hr,he⟩ :=
      intermediate_value_Icc' hsk ((hcont s hs' x).mono (Icc_subset_Icc hs hv.2)) hh
    have hrc : c ≤ r := hc.1.2 ⟨⟨hr.1, hr.2.trans (hkc.le.trans hc.2.1.le)⟩,he⟩
    linarith [hr.2]
  have hct : c ∈ Icc (s+k) T := ⟨hkc.le,hc.2.1.le⟩
  have hnew : firstContact Z T (s+k) (Z s x (s+k)) c := by
    refine ⟨⟨⟨hct, ?_⟩, ?_⟩,hc.2.1,?_⟩
    · rw [hpath hct]
      exact hc.1.1.2
    · intro r hr
      apply hc.1.2
      refine ⟨⟨hsk.trans hr.1.1, hr.1.2⟩,?_⟩
      exact hpath hr.1 ▸ hr.2
    · rw [hpath hct]
      exact hc.2.2
  refine ⟨⟨hv.1,hkc.trans hc.2.1,hy,c,hnew⟩,?_⟩
  rw [ttc_eq hnew,ttc_eq hc]
  ring
