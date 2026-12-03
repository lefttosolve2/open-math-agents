import OMAStatements.S_mo_249702
import Mathlib

namespace OMA.X_mo_249702

open Set

lemma pairA (h : ℝ → ℝ) (a t b : ℝ) (hc : ContinuousOn h (Icc a b)) (hat : a < t) (htb : t < b)
    (ha : h a ≤ h t) (hb : h b ≤ h t) :
    ∃ s ∈ Icc a b, ∃ u ∈ Icc a b, s ≠ u ∧ h s = h u := by
  rcases le_total (h a) (h b) with hab | hab
  · obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hat.le (hc.mono (Icc_subset_Icc le_rfl htb.le))
      ⟨hab, hb⟩
    exact ⟨s, ⟨hs.1, hs.2.trans htb.le⟩, b, ⟨(hat.trans htb).le, le_rfl⟩,
      (lt_of_le_of_lt hs.2 htb).ne, hseq⟩
  · obtain ⟨u, hu, hueq⟩ := intermediate_value_Icc' htb.le (hc.mono (Icc_subset_Icc hat.le le_rfl))
      ⟨hab, ha⟩
    exact ⟨a, ⟨le_rfl, (hat.trans htb).le⟩, u, ⟨hat.le.trans hu.1, hu.2⟩,
      (lt_of_lt_of_le hat hu.1).ne, hueq.symm⟩

lemma extremum (h : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (∀ x ∈ Icc (0 : ℝ) 1, h x ≤ h t) ∨ (∀ x ∈ Icc (0 : ℝ) 1, h t ≤ h x) := by
  obtain ⟨t1, ht1, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc
  obtain ⟨t2, ht2, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc
  have edge : ∀ x ∈ Icc (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → h x = 0 := by
    intro x hx hx'
    rcases eq_or_lt_of_le hx.1 with e | e
    · rw [← e, h0]
    rcases eq_or_lt_of_le hx.2 with e' | e'
    · rw [e', h1]
    exact absurd ⟨e, e'⟩ hx'
  by_cases i1 : t1 ∈ Ioo (0 : ℝ) 1
  · exact ⟨t1, i1, Or.inl fun x hx => hmax hx⟩
  by_cases i2 : t2 ∈ Ioo (0 : ℝ) 1
  · exact ⟨t2, i2, Or.inr fun x hx => hmin hx⟩
  have e1 := edge t1 ht1 i1
  have e2 := edge t2 ht2 i2
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have z : h (1 / 2) = 0 := le_antisymm (e1 ▸ hmax hm) (e2 ▸ hmin hm)
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl fun x hx => ?_⟩
  rw [z, ← e1]
  exact hmax hx

lemma close_pair (h : ℝ → ℝ) (hc : ContinuousOn h (Icc 0 1)) (h0 : h 0 = 0) (h1 : h 1 = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, s ≠ u ∧ |s - u| < η ∧ h s = h u := by
  obtain ⟨t, ht, hext⟩ := extremum h hc h0 h1
  set a := max 0 (t - η / 3) with ha
  set b := min 1 (t + η / 3) with hb
  have hat : a < t := max_lt ht.1 (by linarith)
  have htb : t < b := lt_min ht.2 (by linarith)
  have a0 : 0 ≤ a := le_max_left _ _
  have b1 : b ≤ 1 := min_le_left _ _
  have aη : t - η / 3 ≤ a := le_max_right _ _
  have bη : b ≤ t + η / 3 := min_le_right _ _
  have sub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc a0 b1
  have aI : a ∈ Icc (0 : ℝ) 1 := ⟨a0, (hat.trans htb).le.trans b1⟩
  have bI : b ∈ Icc (0 : ℝ) 1 := ⟨a0.trans (hat.trans htb).le, b1⟩
  have fin : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, |s - u| < η := by
    intro s hs u hu
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
  rcases hext with hmx | hmn
  · obtain ⟨s, hs, u, hu, hne, heq⟩ := pairA h a t b (hc.mono sub) hat htb (hmx a aI) (hmx b bI)
    exact ⟨s, sub hs, u, sub hu, hne, fin s hs u hu, heq⟩
  · obtain ⟨s, hs, u, hu, hne, heq⟩ := pairA (fun x => -h x) a t b (hc.mono sub).neg hat htb
      (neg_le_neg (hmn a aI)) (neg_le_neg (hmn b bI))
    exact ⟨s, sub hs, u, sub hu, hne, fin s hs u hu, neg_inj.1 heq⟩

end OMA.X_mo_249702

open OMA.X_mo_249702 Set in
theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hc hinj h0 h1 chords
  refine ⟨?_, ?_, ?_⟩
  · let K : Set (ℝ × ℝ) :=
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ (fun p : ℝ × ℝ => (γ p.2 - γ p.1).2) ⁻¹' {0}
    have hcp : ContinuousOn (fun p : ℝ × ℝ => γ p.2 - γ p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hc.comp continuous_snd.continuousOn fun p hp => hp.2).sub
        (hc.comp continuous_fst.continuousOn fun p hp => hp.1)
    have hK : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((continuous_snd.comp_continuousOn hcp).preimage_isClosed_of_isClosed
          (isCompact_Icc.prod isCompact_Icc).isClosed isClosed_singleton) inter_subset_left
    have hG : IsCompact ((fun p : ℝ × ℝ => (γ p.2 - γ p.1).1) '' K) :=
      hK.image_of_continuousOn ((continuous_fst.comp_continuousOn hcp).mono inter_subset_left)
    have eq : chords = ((fun p : ℝ × ℝ => (γ p.2 - γ p.1).1) '' K) ∩ Ici 0 := by
      ext d
      constructor
      · rintro ⟨hd, s, hs, t, ht, hst⟩
        refine ⟨⟨(s, t), ⟨⟨hs, ht⟩, ?_⟩, ?_⟩, hd⟩
        · show (γ t - γ s).2 = 0
          rw [hst]
        · show (γ t - γ s).1 = d
          rw [hst]
      · rintro ⟨⟨p, ⟨⟨hs, ht⟩, hp⟩, rfl⟩, hd⟩
        exact ⟨hd, p.1, hs, p.2, ht, Prod.ext rfl hp⟩
    rw [eq]
    exact hG.inter_right isClosed_Ici
  · exact ⟨zero_le_one, 0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one,
      by rw [h0, h1]; simp⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
    have hh : ContinuousOn (fun t => (γ t).2) (Icc 0 1) := continuous_snd.comp_continuousOn hc
    obtain ⟨s, hs, u, hu, hsu, hlt, heq⟩ :=
      close_pair (fun t => (γ t).2) hh (by simp [h0]) (by simp [h1]) δ hδ
    have hne : (γ s).1 ≠ (γ u).1 := by
      intro hx
      exact hsu (hinj hs hu (Prod.ext hx heq))
    have hd : dist (γ s) (γ u) < ε := hδ' s hs u hu (by rw [Real.dist_eq]; exact hlt)
    have h1d : |(γ s).1 - (γ u).1| < ε := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hd
    rcases lt_or_gt_of_ne hne with hl | hl
    · refine ⟨(γ u).1 - (γ s).1, ⟨⟨by linarith, s, hs, u, hu, Prod.ext rfl ?_⟩, ?_⟩, ?_⟩
      · simp only [Prod.snd_sub]
        rw [← heq]
        simp
      · simp only [mem_singleton_iff]
        linarith
      · rw [Real.dist_eq, abs_sub_comm, sub_zero, abs_sub_comm]
        exact h1d
    · refine ⟨(γ s).1 - (γ u).1, ⟨⟨by linarith, u, hu, s, hs, Prod.ext rfl ?_⟩, ?_⟩, ?_⟩
      · simp only [Prod.snd_sub]
        rw [heq]
        simp
      · simp only [mem_singleton_iff]
        linarith
      · rw [Real.dist_eq, abs_sub_comm, sub_zero]
        exact h1d
