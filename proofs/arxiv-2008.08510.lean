import OMAStatements.S_arxiv_2008_08510
import Mathlib

open OMA.S_arxiv_2008_08510
open Filter Set
open scoped Topology

namespace OMA.P_arxiv_2008_08510

/-- Sign of `f` to the right / left of a root with negative derivative. -/
lemma sign_near {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hd : d < 0) (hx : f x = 0) :
    (∀ᶠ y in 𝓝[>] x, f y < 0) ∧ (∀ᶠ y in 𝓝[<] x, 0 < f y) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ y in 𝓝[≠] x, slope f x y < 0 := hs.eventually_lt_const hd
  constructor
  · have h1 : ∀ᶠ y in 𝓝[>] x, slope f x y < 0 :=
      hev.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field, hx, sub_zero] at hy
    have hpos : 0 < y - x := sub_pos.mpr hyx
    exact (div_neg_iff.mp hy).elim (fun h => by linarith [h.1, h.2]) (fun h => h.1)
  · have h1 : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 :=
      hev.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field, hx, sub_zero] at hy
    have hneg : y - x < 0 := sub_neg.mpr hyx
    exact (div_neg_iff.mp hy).elim (fun h => h.1) (fun h => by linarith [h.1, h.2])

lemma no_two_roots {b : ℝ} {f : ℝ → ℝ} (hC : ContDiffOn ℝ 1 f (Ioo 0 b))
    (hd : ∀ x ∈ Ioo 0 b, f x = 0 → deriv f x < 0)
    {x1 x2 : ℝ} (h1 : x1 ∈ Ioo 0 b) (h2 : x2 ∈ Ioo 0 b) (h12 : x1 < x2)
    (hf1 : f x1 = 0) (hf2 : f x2 = 0) : False := by
  have hD : DifferentiableOn ℝ f (Ioo 0 b) := hC.differentiableOn (by norm_num)
  have hDA : ∀ x ∈ Ioo 0 b, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hD x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
  have hcont : ContinuousOn f (Ioo 0 b) := hD.continuousOn
  -- a point just right of x1 where f is negative
  obtain ⟨y1, hy1f, hy1⟩ : ∃ y1, f y1 < 0 ∧ y1 ∈ Ioo x1 x2 :=
    (((sign_near (hDA x1 h1) (hd x1 h1 hf1) hf1).1.and (Ioo_mem_nhdsGT h12)).exists)
  have hsub : Icc y1 x2 ⊆ Ioo 0 b := fun z hz =>
    ⟨by linarith [h1.1, hy1.1, hz.1], by linarith [h2.2, hz.2]⟩
  set S : Set ℝ := Icc y1 x2 ∩ f ⁻¹' Ici 0 with hS
  have hSc : IsClosed S :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hx2S : x2 ∈ S := ⟨⟨hy1.2.le, le_rfl⟩, by simp [hf2]⟩
  have hSne : S.Nonempty := ⟨x2, hx2S⟩
  have hSbdd : BddBelow S := ⟨y1, fun z hz => hz.1.1⟩
  set c := sInf S with hc
  have hcS : c ∈ S := hSc.csInf_mem hSne hSbdd
  have hfc : 0 ≤ f c := hcS.2
  have hcI : c ∈ Icc y1 x2 := hcS.1
  have hbelow : ∀ z ∈ Icc y1 x2, z < c → f z < 0 := by
    intro z hz hzc
    by_contra hcon
    have : z ∈ S := ⟨hz, by simpa using (not_lt.mp hcon)⟩
    have := csInf_le hSbdd this
    linarith
  have hyc : y1 < c := by
    rcases eq_or_lt_of_le hcI.1 with h | h
    · rw [← h] at hfc; linarith
    · exact h
  have hfc0 : f c = 0 := by
    rcases eq_or_lt_of_le hfc with h | h
    · exact h.symm
    · exfalso
      have hcont' : ContinuousOn f (Icc y1 c) :=
        hcont.mono (fun z hz => hsub ⟨hz.1, hz.2.trans hcI.2⟩)
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hyc.le hcont' ⟨hy1f.le, hfc⟩
      have hzc : z < c := by
        rcases eq_or_lt_of_le hz.2 with h' | h'
        · rw [h'] at hfz; linarith
        · exact h'
      have := hbelow z ⟨hz.1, hz.2.trans hcI.2⟩ hzc
      linarith
  have hcb : c ∈ Ioo 0 b := hsub hcI
  have hleft := (sign_near (hDA c hcb) (hd c hcb hfc0) hfc0).2
  obtain ⟨z, hz, hzI⟩ := (hleft.and (Ioo_mem_nhdsLT hyc)).exists
  have := hbelow z ⟨hzI.1.le, hzI.2.le.trans hcI.2⟩ hzI.2
  linarith

end OMA.P_arxiv_2008_08510

open OMA.P_arxiv_2008_08510 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hC _ _ hex hd
  obtain ⟨x0, hx0, hfx0⟩ := hex
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x0 with h | h | h
  · exact (no_two_roots hC hd hy hx0 h hfy hfx0).elim
  · exact h
  · exact (no_two_roots hC hd hx0 hy h hfx0 hfy).elim
