import OMAStatements.S_arxiv_2008_08510

namespace OMA.P_arxiv_2008_08510

open OMA.S_arxiv_2008_08510 Filter Set
open scoped Topology

private lemma exists_lt_of_deriv_neg_right {b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo 0 b)) {x y : ℝ} (hx : x ∈ Ioo 0 b) (hxy : x < y)
    (hfx : f x = 0) (hdx : deriv f x < 0) :
    ∃ a ∈ Ioo x y, f a < 0 := by
  have hda : HasDerivAt f (deriv f x) x :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hslope := hda.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < y - x ∧ t⁻¹ • (f (x + t) - f x) < 0 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hxy)))
      (hslope.eventually (gt_mem_nhds hdx))
  obtain ⟨t, ⟨hty, hneg⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨x + t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hfx, sub_zero, smul_eq_mul] at hneg
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht0
  nlinarith

private lemma exists_gt_of_deriv_neg_left {b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo 0 b)) {a y : ℝ} (hy : y ∈ Ioo 0 b) (hay : a < y)
    (hfy : f y = 0) (hdy : deriv f y < 0) :
    ∃ c ∈ Ioo a y, 0 < f c := by
  have hda : HasDerivAt f (deriv f y) y :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hslope := hda.tendsto_slope_zero_left
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), a - y < t ∧ t⁻¹ • (f (y + t) - f y) < 0 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr hay)))
      (hslope.eventually (gt_mem_nhds hdy))
  obtain ⟨t, ⟨hta, hneg⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨y + t, ⟨by linarith, by linarith⟩, ?_⟩
  rw [hfy, sub_zero, smul_eq_mul] at hneg
  have hinv : t⁻¹ < 0 := inv_lt_zero.mpr ht0
  nlinarith

theorem solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ ⟨x₀, hx₀, hfx₀⟩ hneg
  refine ⟨x₀, ⟨hx₀, hfx₀⟩, ?_⟩
  intro y ⟨hy, hfy⟩
  by_contra hne
  -- WLOG x₁ < x₂ are two roots in (0, b)
  suffices hno : ∀ x₁ x₂ : ℝ, x₁ ∈ Ioo 0 b → x₂ ∈ Ioo 0 b → x₁ < x₂ →
      f x₁ = 0 → f x₂ = 0 → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno y x₀ hy hx₀ hlt hfy hfx₀
    · exact hno x₀ y hx₀ hy hgt hfx₀ hfy
  intro x₁ x₂ hx₁ hx₂ hlt hfx₁ hfx₂
  obtain ⟨a, ⟨hx₁a, hax₂⟩, hfa⟩ := exists_lt_of_deriv_neg_right hf hx₁ hlt hfx₁ (hneg x₁ hx₁ hfx₁)
  obtain ⟨c, ⟨hac, hcx₂⟩, hfc⟩ := exists_gt_of_deriv_neg_left hf hx₂ hax₂ hfx₂ (hneg x₂ hx₂ hfx₂)
  have hsub : Icc a c ⊆ Ioo 0 b := fun t ht =>
    ⟨lt_trans hx₁.1 (lt_of_lt_of_le hx₁a ht.1), lt_trans (lt_of_le_of_lt ht.2 hcx₂) hx₂.2⟩
  have hcont : ContinuousOn f (Icc a c) := hf.continuousOn.mono hsub
  let S : Set ℝ := {z ∈ Icc a c | f z = 0}
  have hS_ne : S.Nonempty := by
    have h0 : (0 : ℝ) ∈ Icc (f a) (f c) := ⟨hfa.le, hfc.le⟩
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hac.le hcont h0
    exact ⟨z, hz, hfz⟩
  have hS_compact : IsCompact S := by
    have hcl : IsClosed {z : Icc a c | f z.val = 0} :=
      isClosed_eq (hcont.domRestrict) continuous_const
    have hcomp_sub : IsCompact {z : Icc a c | f z.val = 0} :=
      (isCompact_iff_compactSpace.mp isCompact_Icc).isCompact_univ.of_isClosed_subset hcl (subset_univ _)
    have himg : (Subtype.val : Icc a c → ℝ) '' {z : Icc a c | f z.val = 0} = S := by
      ext z
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right, S]
      tauto
    rw [← himg]
    exact hcomp_sub.image continuous_subtype_val
  obtain ⟨z₀, hz₀S, hz₀_min⟩ := hS_compact.exists_isMinOn hS_ne continuousOn_id
  have hz₀_mem : z₀ ∈ Icc a c := hz₀S.1
  have hfz₀ : f z₀ = 0 := hz₀S.2
  have haz₀ : a < z₀ := lt_of_le_of_ne hz₀_mem.1 (fun h => by subst h; linarith)
  have hz₀_ioo : z₀ ∈ Ioo 0 b := hsub hz₀_mem
  have hneg_left : ∀ t ∈ Ico a z₀, f t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hsub_t : Icc a t ⊆ Icc a c := Icc_subset_Icc_right (le_trans ht.2.le hz₀_mem.2)
    have h0 : (0 : ℝ) ∈ Icc (f a) (f t) := ⟨hfa.le, hge⟩
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub_t) h0
    have hwS : w ∈ S := ⟨hsub_t hw, hfw⟩
    have hle : z₀ ≤ w := isMinOn_iff.mp hz₀_min w hwS
    linarith [hw.2, ht.2]
  have hdz₀ : HasDerivAt f (deriv f z₀) z₀ :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hz₀_ioo)).hasDerivAt
  have hslope := hdz₀.tendsto_slope_zero_left
  have hge0 : 0 ≤ deriv f z₀ := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr haz₀)), self_mem_nhdsWithin] with t ht1 ht2
    have htz : z₀ + t ∈ Ico a z₀ := ⟨by linarith [mem_Ioi.mp ht1], by linarith [mem_Iio.mp ht2]⟩
    have hft : f (z₀ + t) < 0 := hneg_left (z₀ + t) htz
    rw [hfz₀, sub_zero, smul_eq_mul]
    have hinv : t⁻¹ < 0 := inv_lt_zero.mpr ht2
    nlinarith
  linarith [hneg z₀ hz₀_ioo hfz₀]

end OMA.P_arxiv_2008_08510

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main :=
  OMA.P_arxiv_2008_08510.solution
