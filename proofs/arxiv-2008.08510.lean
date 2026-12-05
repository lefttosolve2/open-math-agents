import OMAStatements.S_arxiv_2008_08510
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hder
  have hcont : ContinuousOn f (Set.Ioo 0 b) := hf.continuousOn
  have hslope : ∀ x ∈ Set.Ioo 0 b, f x = 0 → ∀ᶠ y in 𝓝[≠] x, slope f x y < 0 := by
    intro x hx hx0
    have hd : HasDerivAt f (deriv f x) x :=
      ((hf.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    exact (hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const (hder x hx hx0)
  have hR : ∀ x ∈ Set.Ioo 0 b, f x = 0 → ∀ᶠ y in 𝓝[>] x, f y < 0 := by
    intro x hx hx0
    have hs' : ∀ᶠ y in 𝓝[>] x, slope f x y < 0 :=
      (hslope x hx hx0).filter_mono (nhdsWithin_mono x (fun y (hy : x < y) => ne_of_gt hy))
    filter_upwards [hs', self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, hx0, sub_zero] at hy
    have hpos : 0 < y - x := sub_pos.2 hxy
    by_contra hneg
    push Not at hneg
    exact absurd hy (not_lt.2 (div_nonneg hneg hpos.le))
  have hL : ∀ x ∈ Set.Ioo 0 b, f x = 0 → ∀ᶠ y in 𝓝[<] x, 0 < f y := by
    intro x hx hx0
    have hs' : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 :=
      (hslope x hx hx0).filter_mono (nhdsWithin_mono x (fun y (hy : y < x) => ne_of_lt hy))
    filter_upwards [hs', self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, hx0, sub_zero] at hy
    have hneg : y - x < 0 := sub_neg.2 hxy
    by_contra hle
    push Not at hle
    exact absurd hy (not_lt.2 (div_nonneg_of_nonpos hle hneg.le))
  have key : ∀ x1 x2, x1 ∈ Set.Ioo 0 b → x2 ∈ Set.Ioo 0 b → f x1 = 0 → f x2 = 0 →
      x1 < x2 → False := by
    intro x1 x2 h1 h2 e1 e2 hlt
    obtain ⟨a, haneg, ha⟩ := ((hR x1 h1 e1).and (Ioo_mem_nhdsGT hlt)).exists
    obtain ⟨c, hcpos, hc⟩ := ((hL x2 h2 e2).and (Ioo_mem_nhdsLT ha.2)).exists
    have hsub : Set.Icc a c ⊆ Set.Ioo 0 b := fun y hy =>
      ⟨lt_of_lt_of_le (h1.1.trans ha.1) hy.1, lt_of_le_of_lt hy.2 (hc.2.trans h2.2)⟩
    have hTclosed : IsClosed (Set.Icc a c ∩ f ⁻¹' Set.Iic 0) :=
      (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hTne : (Set.Icc a c ∩ f ⁻¹' Set.Iic 0).Nonempty := ⟨a, ⟨le_rfl, hc.1.le⟩, haneg.le⟩
    have hTbdd : BddAbove (Set.Icc a c ∩ f ⁻¹' Set.Iic 0) := ⟨c, fun y hy => hy.1.2⟩
    have htT := hTclosed.csSup_mem hTne hTbdd
    generalize ht : sSup (Set.Icc a c ∩ f ⁻¹' Set.Iic 0) = t at htT
    have hft : f t ≤ 0 := htT.2
    have htc : t < c := lt_of_le_of_ne htT.1.2 (fun h => by
      rw [h] at hft; exact absurd hft (not_le.2 hcpos))
    have htmem : t ∈ Set.Ioo 0 b := hsub htT.1
    have hev : ∀ᶠ y in 𝓝[>] t, f y < 0 := by
      rcases lt_or_eq_of_le hft with h | h
      · have hca : ContinuousAt f t := hcont.continuousAt (isOpen_Ioo.mem_nhds htmem)
        exact (hca.tendsto.eventually_lt_const h).filter_mono nhdsWithin_le_nhds
      · exact hR t htmem h
    obtain ⟨y, hyneg, hy⟩ := (hev.and (Ioo_mem_nhdsGT htc)).exists
    have hyT : y ∈ Set.Icc a c ∩ f ⁻¹' Set.Iic 0 := ⟨⟨htT.1.1.trans hy.1.le, hy.2.le⟩, hyneg.le⟩
    have := le_csSup hTbdd hyT
    rw [ht] at this
    exact absurd this (not_le.2 hy.1)
  obtain ⟨x0, hx0, hfx0⟩ := hex
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x0 with h | h | h
  · exact (key y x0 hy hx0 hfy hfx0 h).elim
  · exact h
  · exact (key x0 y hx0 hy hfx0 hfy h).elim
