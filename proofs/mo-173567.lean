import OMAStatements.S_mo_173567
import Mathlib

-- Problem: mo-173567
-- Upstream: https://mathoverflow.net/questions/173567
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux173567

open Set Filter Topology

lemma glue (f γ₁ γ₂ : ℝ → ℝ) (a₁ b₁ a₂ b₂ t₀ : ℝ) (h1 : t₀ ∈ Ioo a₁ b₁) (h2 : t₀ ∈ Ioo a₂ b₂)
    (hγ₁ : ∀ s ∈ Ioo a₁ b₁, HasDerivAt γ₁ (f (γ₁ s)) s)
    (hγ₂ : ∀ s ∈ Ioo a₂ b₂, HasDerivAt γ₂ (f (γ₂ s)) s) (he : γ₁ t₀ = γ₂ t₀) :
    ∀ s ∈ Ioo a₁ b₂, HasDerivAt (fun s => if s ≤ t₀ then γ₁ s else γ₂ s)
      (f (if s ≤ t₀ then γ₁ s else γ₂ s)) s := by
  intro s hs
  rcases lt_trichotomy s t₀ with hlt | heq | hgt
  · rw [if_pos hlt.le]
    refine (hγ₁ s ⟨hs.1, hlt.trans h1.2⟩).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp [le_of_lt (show x < t₀ from hx)]
  · subst heq
    rw [if_pos le_rfl]
    have hL : HasDerivWithinAt (fun u => if u ≤ s then γ₁ u else γ₂ u) (f (γ₁ s)) (Iic s) s := by
      refine (hγ₁ s h1).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        simp [show x ≤ s from hx]
      · simp
    have hR : HasDerivWithinAt (fun u => if u ≤ s then γ₁ u else γ₂ u) (f (γ₁ s)) (Ici s) s := by
      rw [he]
      refine (hγ₂ s h2).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        by_cases hxs : x ≤ s
        · have : x = s := le_antisymm hxs hx
          subst this
          simp [he]
        · simp [hxs]
      · simp [he]
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.mpr hgt)]
    refine (hγ₂ s ⟨h2.1.trans hgt, hs.2⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    simp [not_le.mpr (show t₀ < x from hx)]

lemma pos_right (γ : ℝ → ℝ) (c b : ℝ) (hd : HasDerivAt γ c 0) (h0 : γ 0 = 0) (hc : 0 < c)
    (hb : 0 < b) : ∃ t ∈ Ioo 0 b, 0 < γ t := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds hc)
  have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope γ 0 t :=
    nhdsWithin_mono _ (fun x hx => ne_of_gt hx) h
  obtain ⟨t, ht, hts⟩ := (h'.and (Ioo_mem_nhdsGT hb)).exists
  refine ⟨t, hts, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact (div_pos_iff_of_pos_right hts.1).mp ht

lemma pos_left (γ : ℝ → ℝ) (c a : ℝ) (hd : HasDerivAt γ c 0) (h0 : γ 0 = 0) (hc : c < 0)
    (ha : a < 0) : ∃ t ∈ Ioo a 0, 0 < γ t := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hc)
  have h' : ∀ᶠ t in 𝓝[<] (0:ℝ), slope γ 0 t < 0 :=
    nhdsWithin_mono _ (fun x hx => ne_of_lt hx) h
  obtain ⟨t, ht, hts⟩ := (h'.and (Ioo_mem_nhdsLT ha)).exists
  refine ⟨t, hts, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  by_contra hn
  push Not at hn
  have := div_nonneg_of_nonpos hn hts.2.le
  linarith

end OMA.Aux173567

open OMA.Aux173567 OMA.S_mo_173567 in
theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  intro f _ H
  have hn5 : ¬ InFlowDomain f 0 5 := by
    rw [H]; norm_num
  have hn5' : ¬ InFlowDomain f 0 (-5) := by
    rw [H]; norm_num
  obtain ⟨a, b, ha, hb, -, -, γ, hγ0, hγ⟩ := (H 0 (1/2)).2 (Or.inr (by norm_num [abs_of_pos]))
  have hd : HasDerivAt γ (f 0) 0 := by simpa [hγ0] using hγ 0 ⟨ha, hb⟩
  rcases lt_trichotomy (f 0) 0 with hneg | hzero | hpos
  · obtain ⟨t₀, ht₀, hpt⟩ := pos_left γ (f 0) a hd hγ0 hneg ha
    obtain ⟨a', b', ha', hb', hat, -, γ', hγ'0, hγ'⟩ := (H (γ t₀) (-5 - t₀)).2 (Or.inl hpt)
    apply hn5'
    refine ⟨a' + t₀, b, by linarith [ht₀.2], hb, by linarith, by linarith,
      fun s => if s ≤ t₀ then γ' (s - t₀) else γ s, ?_, ?_⟩
    · simp [not_le.mpr ht₀.2, hγ0]
    · exact glue f (fun s => γ' (s - t₀)) γ (a' + t₀) (b' + t₀) a b t₀
        ⟨by linarith, by linarith⟩ ⟨ht₀.1, ht₀.2.trans hb⟩
        (fun s hs => (hγ' (s - t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_sub_const s t₀)
        hγ (by simp [hγ'0])
  · apply hn5
    exact ⟨-1, 6, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => 0, rfl,
      fun s _ => by rw [hzero]; exact hasDerivAt_const s 0⟩
  · obtain ⟨t₀, ht₀, hpt⟩ := pos_right γ (f 0) b hd hγ0 hpos hb
    obtain ⟨a', b', ha', hb', -, htb, γ', hγ'0, hγ'⟩ := (H (γ t₀) (5 - t₀)).2 (Or.inl hpt)
    apply hn5
    refine ⟨a, b' + t₀, ha, by linarith [ht₀.1], by linarith, by linarith,
      fun s => if s ≤ t₀ then γ s else γ' (s - t₀), ?_, ?_⟩
    · simp [ht₀.1.le, hγ0]
    · exact glue f γ (fun s => γ' (s - t₀)) a b (a' + t₀) (b' + t₀) t₀
        ⟨ha.trans ht₀.1, ht₀.2⟩ ⟨by linarith, by linarith⟩ hγ
        (fun s hs => (hγ' (s - t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_sub_const s t₀)
        (by simp [hγ'0])
