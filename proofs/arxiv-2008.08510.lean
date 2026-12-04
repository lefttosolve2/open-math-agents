import OMAStatements.S_arxiv_2008_08510

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hd
  have hnear (x : ℝ) (hx : x ∈ Ioo 0 b) (h0 : f x = 0) :
      (∀ᶠ t in 𝓝[<] x, 0 < f t) ∧ (∀ᶠ t in 𝓝[>] x, f t < 0) := by
    have hdiff : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    obtain ⟨hL,hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt
    constructor
    · have he := hL.eventually (gt_mem_nhds (hd x hx h0))
      filter_upwards [he, self_mem_nhdsWithin] with t ht htx
      rw [slope_comm] at ht
      rw [← h0]
      exact (slope_neg_iff_of_le (show t < x from htx).le).mp ht
    · have he := hR.eventually (gt_mem_nhds (hd x hx h0))
      filter_upwards [he, self_mem_nhdsWithin] with t ht hxt
      rw [← h0]
      exact (slope_neg_iff_of_le (show x < t from hxt).le).mp ht
  have hroot (s t : ℝ) (hs : 0 < s) (ht : t < b) (hst : s ≤ t)
      (hfs : f s < 0) (hft : 0 < f t) :
      ∃ z ∈ Icc s t, f z = 0 := by
    have hc : ContinuousOn f (Icc s t) :=
      hf.continuousOn.mono fun _ hx => ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
    exact (intermediate_value_Icc hst hc) ⟨hfs.le,hft.le⟩
  have hnos (x y : ℝ) (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b)
      (hfx : f x = 0) (hfy : f y = 0) (hxy : x < y) : False := by
    have he₁ : ∀ᶠ z in 𝓝[>] x, z < y := nhdsWithin_le_nhds (gt_mem_nhds hxy)
    have hex : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
    obtain ⟨s, hxs, hsy, hfs⟩ := (hex.and (he₁.and (hnear x hx hfx).2)).exists
    have he₂ : ∀ᶠ z in 𝓝[<] y, s < z := nhdsWithin_le_nhds (lt_mem_nhds hsy)
    have hey : ∀ᶠ z in 𝓝[<] y, z < y := self_mem_nhdsWithin
    obtain ⟨t, hty, hst, hft⟩ := (hey.and (he₂.and (hnear y hy hfy).1)).exists
    have hs₀ : 0 < s := hx.1.trans hxs
    have htb : t < b := hty.trans hy.2
    let S : Set ℝ := Icc s t ∩ f ⁻¹' {0}
    have hS : IsCompact S := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      have hc : ContinuousOn f (Icc s t) :=
        hf.continuousOn.mono fun z hz => ⟨hs₀.trans_le hz.1, hz.2.trans_lt htb⟩
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hnon : S.Nonempty := by
      obtain ⟨z,hz,hfz⟩ := hroot s t hs₀ htb hst.le hfs hft
      exact ⟨z,hz,hfz⟩
    obtain ⟨z,hz⟩ := hS.exists_isLeast hnon
    have hz' : z ∈ Icc s t ∧ f z = 0 := hz.1
    have hsz : s < z := by
      refine lt_of_le_of_ne hz'.1.1 ?_
      intro e
      rw [← e] at hz'
      linarith [hz'.2]
    have he₃ : ∀ᶠ q in 𝓝[<] z, s < q := nhdsWithin_le_nhds (lt_mem_nhds hsz)
    have hzb : z < b := hz'.1.2.trans_lt htb
    have hez : ∀ᶠ q in 𝓝[<] z, q < z := self_mem_nhdsWithin
    obtain ⟨q, hqz, hsq, hfq⟩ := (hez.and (he₃.and
      (hnear z ⟨hs₀.trans hsz, hzb⟩ hz'.2).1)).exists
    obtain ⟨r,hr,hfr⟩ := hroot s q hs₀ (hqz.trans hzb) hsq.le hfs hfq
    have hrs : r ∈ S := ⟨⟨hr.1, hr.2.trans (hqz.le.trans hz'.1.2)⟩, hfr⟩
    exact (not_lt_of_ge (hz.2 hrs)) (hr.2.trans_lt hqz)
  obtain ⟨x,hx,hfx⟩ := hex
  refine ⟨x, ⟨hx,hfx⟩, ?_⟩
  rintro y ⟨hy,hfy⟩
  apply le_antisymm
  · exact le_of_not_gt (fun h => hnos x y hx hy hfx hfy h)
  · exact le_of_not_gt (fun h => hnos y x hy hx hfy hfx h)
