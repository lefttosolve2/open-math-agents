import OMAStatements.S_mo_249702

open Set

private theorem near_equal_at_max {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {p : ℝ} (hp : p ∈ Ioo 0 1) (hmax : IsMaxOn g (Icc 0 1) p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      s < t ∧ t - s < δ ∧ g s = g t := by
  let η := min (δ / 3) (min (p / 2) ((1 - p) / 2))
  have hη : 0 < η := lt_min (by positivity)
    (lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2)))
  have hηδ : η ≤ δ / 3 := min_le_left _ _
  have hηp : η ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ (1 - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a := p - η
  let b := p + η
  have hap : a < p := by dsimp [a]; linarith
  have hpb : p < b := by dsimp [b]; linarith
  have ha : a ∈ Icc 0 1 := ⟨by dsimp [a]; linarith [hp.1], hap.le.trans hp.2.le⟩
  have hb : b ∈ Icc 0 1 := ⟨hp.1.le.trans hpb.le, by dsimp [b]; linarith [hp.2]⟩
  have hpp : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hab : b - a < δ := by dsimp [a, b]; linarith
  by_cases h₁ : g a = g p
  · exact ⟨a, ha, p, hpp, hap, by linarith, h₁⟩
  by_cases h₂ : g b = g p
  · exact ⟨p, hpp, b, hb, hpb, by linarith, h₂.symm⟩
  let c := (max (g a) (g b) + g p) / 2
  have hm : max (g a) (g b) < g p := max_lt
    (lt_of_le_of_ne (hmax ha) h₁) (lt_of_le_of_ne (hmax hb) h₂)
  have hcp : c < g p := by dsimp [c]; linarith
  have hca : g a ≤ c := by dsimp [c]; linarith [le_max_left (g a) (g b)]
  have hcb : g b ≤ c := by dsimp [c]; linarith [le_max_right (g a) (g b)]
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc hap.le
    (hg.mono (Icc_subset_Icc ha.1 hpp.2)) ⟨hca, hcp.le⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hpb.le
    (hg.mono (Icc_subset_Icc hpp.1 hb.2)) ⟨hcb, hcp.le⟩
  have hsp : s < p := lt_of_le_of_ne hs.2 (fun h => hcp.ne (h ▸ hsc.symm))
  refine ⟨s, Icc_subset_Icc ha.1 hpp.2 hs, t, Icc_subset_Icc hpp.1 hb.2 ht,
    hsp.trans_le ht.1, ?_, hsc.trans htc.symm⟩
  linarith [hs.1, ht.2]

theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hγ hinj h0 h1
  let S := Icc (0 : ℝ) 1
  let chords := {d : ℝ | 0 ≤ d ∧ ∃ s ∈ S, ∃ t ∈ S, γ t - γ s = (d, 0)}
  change IsCompact chords ∧ 1 ∈ chords ∧ 0 ∈ closure (chords \ {0})
  let x (s : ℝ) := (γ s).1
  let y (s : ℝ) := (γ s).2
  have hx : ContinuousOn x S := continuous_fst.comp_continuousOn hγ
  have hy : ContinuousOn y S := continuous_snd.comp_continuousOn hγ
  have h0y : y 0 = 0 := congrArg Prod.snd h0
  have h1y : y 1 = 0 := congrArg Prod.snd h1
  have hpair {s t : ℝ} {d : ℝ} :
      γ t - γ s = (d, 0) ↔ x t - x s = d ∧ y t = y s := by
    rw [Prod.ext_iff]
    change x t - x s = d ∧ y t - y s = 0 ↔ _
    rw [sub_eq_zero]
  refine ⟨?_, ⟨by norm_num, 0, ⟨by norm_num, by norm_num⟩, 1,
    ⟨by norm_num, by norm_num⟩, by rw [h0, h1]; norm_num⟩, ?_⟩
  · let T : Set (ℝ × ℝ) := {p ∈ S ×ˢ S | y p.1 = y p.2}
    have hT : IsCompact T := by
      let F : (ℝ × ℝ) → ℝ := fun p => y p.1
      let G : (ℝ × ℝ) → ℝ := fun p => y p.2
      have hF : ContinuousOn F (S ×ˢ S) := hy.comp continuous_fst.continuousOn fun _ h => h.1
      have hG : ContinuousOn G (S ×ˢ S) := hy.comp continuous_snd.continuousOn fun _ h => h.2
      have hfg : IsClosed {p : S ×ˢ S | F p = G p} :=
        isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hF)
          (continuousOn_iff_continuous_domRestrict.mp hG)
      have hProd : IsCompact (S ×ˢ S) := isCompact_Icc.prod isCompact_Icc
      let := isCompact_iff_compactSpace.mp hProd
      have him := hfg.isCompact.image (continuous_subtype_val (p := (· ∈ S ×ˢ S)))
      convert him using 1
      ext p
      constructor
      · rintro ⟨hp, he⟩
        exact ⟨⟨p,hp⟩, he, rfl⟩
      · rintro ⟨⟨p,hp⟩, he, rfl⟩
        exact ⟨hp, he⟩
    have hC : chords = ((fun p : ℝ × ℝ => x p.2 - x p.1) '' T) ∩ Ici 0 := by
      ext d
      constructor
      · rintro ⟨hd, s, hs, t, ht, hc⟩
        obtain ⟨h₁, h₂⟩ := hpair.mp hc
        exact ⟨⟨(s,t), ⟨⟨hs,ht⟩, h₂.symm⟩, h₁⟩, hd⟩
      · rintro ⟨⟨⟨s,t⟩, ⟨⟨hs,ht⟩, h₂⟩, rfl⟩, hd⟩
        exact ⟨hd, s, hs, t, ht, hpair.mpr ⟨rfl,h₂.symm⟩⟩
    rw [hC]
    refine (hT.image_of_continuousOn ((hx.comp continuous_snd.continuousOn
      fun _ hz => hz.1.2).sub (hx.comp continuous_fst.continuousOn
        fun _ hz => hz.1.1))).inter_right isClosed_Ici
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
    have hsmall : ∃ s ∈ S, ∃ t ∈ S, s < t ∧ t - s < δ ∧ y s = y t := by
      by_cases hp : ∃ p ∈ S, 0 < y p
      · obtain ⟨q, hq, hyq⟩ := hp
        obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨q,hq⟩ hy
        have hpos := hyq.trans_le (hm hq)
        have hint : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (by
          intro e; subst p; simpa [h0y] using hpos), lt_of_le_of_ne hp.2 (by
          intro e; subst p; simpa [h1y] using hpos)⟩
        exact near_equal_at_max hy hint hm hδ
      · by_cases hn : ∃ p ∈ S, y p < 0
        · obtain ⟨q,hq,hyq⟩ := hn
          obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨q,hq⟩ hy.neg
          have hneg : y p < 0 := by have h := hm hq; change -y q ≤ -y p at h; linarith
          have hint : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (by
            intro e; subst p; simpa [h0y] using hneg), lt_of_le_of_ne hp.2 (by
            intro e; subst p; simpa [h1y] using hneg)⟩
          obtain ⟨s,hs,t,ht,hst,hd,he⟩ := near_equal_at_max hy.neg hint hm hδ
          exact ⟨s,hs,t,ht,hst,hd, neg_injective he⟩
        · have hz (p : ℝ) (hm : p ∈ S) : y p = 0 :=
            le_antisymm (le_of_not_gt (fun h => hp ⟨p,hm,h⟩))
              (le_of_not_gt (fun h => hn ⟨p,hm,h⟩))
          exact near_equal_at_max hy (p := 1/2) (by norm_num) (by
            intro p hp'
            change y p ≤ y (1/2)
            rw [hz p hp', hz (1/2) (by norm_num [S])]) hδ
    obtain ⟨s, hs, t, ht, hst, hdist, hyEq⟩ := hsmall
    have hc := hclose s hs t ht (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)]; exact hdist)
    have hxNe : x s ≠ x t := fun e => hst.ne (hinj hs ht (Prod.ext e hyEq))
    let d := |x s - x t|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxNe)
    refine ⟨d, ⟨⟨hd.le, ?_⟩, hd.ne'⟩, ?_⟩
    · rcases le_total (x s) (x t) with h | h
      · exact ⟨s,hs,t,ht,hpair.mpr ⟨by dsimp [d]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)],hyEq.symm⟩⟩
      · exact ⟨t,ht,s,hs,hpair.mpr ⟨by dsimp [d]; rw [abs_of_nonneg (sub_nonneg.mpr h)],hyEq⟩⟩
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hd]
      exact hc
