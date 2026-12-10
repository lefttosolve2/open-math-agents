import OMAStatements.S_mo_309897
import Mathlib

namespace OMA.W252
open Filter Topology OMA.S_mo_309897

theorem lim_exists.{u} {X : Type u} [TopologicalSpace X] [ExtremallyDisconnected X]
    (W : Set X) (hWc : IsClosed W) (hWi : interior W = ∅) (φ : X → ℝ)
    (hφ : ContinuousOn φ Wᶜ) (p : X) :
    ∃ y : EReal, Tendsto (fun x => (φ x : EReal)) (𝓝[Wᶜ] p) (𝓝 y) := by
  have hd : Dense Wᶜ := by rw [← interior_eq_empty_iff_dense_compl]; exact hWi
  have : NeBot (𝓝[Wᶜ] p) := mem_closure_iff_nhdsWithin_neBot.mp (hd p)
  have hΦc : ContinuousOn (fun x => (φ x : EReal)) Wᶜ :=
    continuous_coe_real_ereal.comp_continuousOn hφ
  have key : ∀ y1 y2 : EReal, ClusterPt y1 (map (fun x => (φ x : EReal)) (𝓝[Wᶜ] p)) →
      ClusterPt y2 (map (fun x => (φ x : EReal)) (𝓝[Wᶜ] p)) → ¬ y1 < y2 := by
    intro y1 y2 h1 h2 hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hA : IsOpen (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Iio c) :=
      hΦc.isOpen_inter_preimage hWc.isOpen_compl isOpen_Iio
    have hB : IsOpen (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Ioi c) :=
      hΦc.isOpen_inter_preimage hWc.isOpen_compl isOpen_Ioi
    have hAB : Disjoint (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Iio c)
        (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Ioi c) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
      have a1 : (φ x : EReal) < c := hx1
      have a2 : c < (φ x : EReal) := hx2
      exact lt_asymm a1 a2
    have pA : p ∈ closure (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Iio c) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      have ht' : (fun x => (φ x : EReal)) '' (Wᶜ ∩ t) ∈
          map (fun x => (φ x : EReal)) (𝓝[Wᶜ] p) := image_mem_map (inter_mem_nhdsWithin _ ht)
      obtain ⟨w, hw1, x, hx, rfl⟩ := clusterPt_iff_nonempty.mp h1 (Iio_mem_nhds hc1) ht'
      exact ⟨x, hx.2, hx.1, hw1⟩
    have pB : p ∈ closure (Wᶜ ∩ (fun x => (φ x : EReal)) ⁻¹' Set.Ioi c) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      have ht' : (fun x => (φ x : EReal)) '' (Wᶜ ∩ t) ∈
          map (fun x => (φ x : EReal)) (𝓝[Wᶜ] p) := image_mem_map (inter_mem_nhdsWithin _ ht)
      obtain ⟨w, hw1, x, hx, rfl⟩ := clusterPt_iff_nonempty.mp h2 (Ioi_mem_nhds hc2) ht'
      exact ⟨x, hx.2, hx.1, hw1⟩
    have h3 := (hAB.closure_left hB).closure_right (ExtremallyDisconnected.open_closure _ hA)
    exact Set.disjoint_left.mp h3 pA pB
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun x => (φ x : EReal)) (𝓝[Wᶜ] p))
  refine ⟨y, le_nhds_of_unique_clusterPt fun z hz => ?_⟩
  rcases lt_trichotomy z y with h | h | h
  · exact absurd h (key z y hz hy)
  · exact h
  · exact absurd h (key y z hy hz)

theorem uniqueExt.{u} {X : Type u} [TopologicalSpace X] [ExtremallyDisconnected X]
    (W : Set X) (hWc : IsClosed W) (hWi : interior W = ∅) (φ : X → ℝ)
    (hφ : ContinuousOn φ Wᶜ) : HasUniqueExtension W φ := by
  have hd : Dense Wᶜ := by rw [← interior_eq_empty_iff_dense_compl]; exact hWi
  have hNe : ∀ p, NeBot (𝓝[Wᶜ] p) := fun p => mem_closure_iff_nhdsWithin_neBot.mp (hd p)
  have hΦc : ContinuousOn (fun x => (φ x : EReal)) Wᶜ :=
    continuous_coe_real_ereal.comp_continuousOn hφ
  have hlim := lim_exists W hWc hWi φ hφ
  obtain ⟨H, hHdef⟩ : ∃ H : X → EReal, H = extendFrom Wᶜ (fun x => (φ x : EReal)) := ⟨_, rfl⟩
  have hHc : Continuous H := hHdef ▸ continuous_extendFrom hd hlim
  have hHe : ∀ x ∈ Wᶜ, H x = (φ x : EReal) := hHdef ▸ extendFrom_extends hΦc
  have hHt : ∀ p, Tendsto (fun x => (φ x : EReal)) (𝓝[Wᶜ] p) (𝓝 (H p)) := by
    intro p
    have : Tendsto H (𝓝[Wᶜ] p) (𝓝 (H p)) := (hHc.tendsto p).mono_left nhdsWithin_le_nhds
    exact this.congr' (eventually_nhdsWithin_of_forall hHe)
  have hfin : ∀ x, x ∉ H ⁻¹' {⊥, ⊤} → ((H x).toReal : EReal) = H x := by
    intro x hx
    exact EReal.coe_toReal (fun e => hx (Or.inr e)) (fun e => hx (Or.inl e))
  have hZc : IsClosed (H ⁻¹' {⊥, ⊤}) := (Set.toFinite _).isClosed.preimage hHc
  have hZW : H ⁻¹' {⊥, ⊤} ⊆ W := by
    intro x hx
    by_contra hxW
    have hx' : H x = ⊥ ∨ H x = ⊤ := hx
    rw [hHe x hxW] at hx'
    rcases hx' with h | h
    · exact EReal.coe_ne_bot _ h
    · exact EReal.coe_ne_top _ h
  have hcont : ContinuousOn (fun x => (H x).toReal) (H ⁻¹' {⊥, ⊤})ᶜ :=
    EReal.continuousOn_toReal.comp hHc.continuousOn (fun x hx => hx)
  have hSA : IsSelfAdjointFn (H ⁻¹' {⊥, ⊤}) (fun x => (H x).toReal) := by
    refine ⟨hZc, ?_, hcont, ?_⟩
    · exact Set.eq_empty_of_subset_empty (hWi ▸ interior_mono hZW)
    · intro p hp
      rw [tendsto_atTop]
      intro M
      have hp' : H p = ⊥ ∨ H p = ⊤ := hp
      have hct : Tendsto H (𝓝[(H ⁻¹' {⊥, ⊤})ᶜ] p) (𝓝 (H p)) :=
        (hHc.tendsto p).mono_left nhdsWithin_le_nhds
      rcases hp' with hb | ht
      · rw [hb] at hct
        have h1 : ∀ᶠ q in 𝓝[(H ⁻¹' {⊥, ⊤})ᶜ] p, H q < ((-M : ℝ) : EReal) :=
          hct.eventually (Iio_mem_nhds (EReal.bot_lt_coe _))
        filter_upwards [h1, self_mem_nhdsWithin] with q hq hqZ
        rw [← hfin q hqZ, EReal.coe_lt_coe_iff] at hq
        exact le_abs.mpr (Or.inr (by linarith))
      · rw [ht] at hct
        have h1 : ∀ᶠ q in 𝓝[(H ⁻¹' {⊥, ⊤})ᶜ] p, ((M : ℝ) : EReal) < H q :=
          hct.eventually (Ioi_mem_nhds (EReal.coe_lt_top _))
        filter_upwards [h1, self_mem_nhdsWithin] with q hq hqZ
        rw [← hfin q hqZ, EReal.coe_lt_coe_iff] at hq
        exact le_abs.mpr (Or.inl hq.le)
  refine ⟨H ⁻¹' {⊥, ⊤}, fun x => (H x).toReal, ⟨hSA, hZW, fun x hx => ?_⟩, ?_⟩
  · show (H x).toReal = φ x
    rw [hHe x hx]; exact EReal.toReal_coe _
  · rintro Z' h' ⟨⟨hZ'c, hZ'i, hh'c, hh't⟩, hZ'W, hh'e⟩
    have hsub : Wᶜ ⊆ Z'ᶜ := Set.compl_subset_compl.mpr hZ'W
    have heq' : ∀ p, h' =ᶠ[𝓝[Wᶜ] p] φ := fun p => eventually_nhdsWithin_of_forall hh'e
    have hZeq : Z' = H ⁻¹' {⊥, ⊤} := by
      apply Set.Subset.antisymm
      · intro p hp
        by_contra hpZ
        have := hNe p
        have t1 : Tendsto φ (𝓝[Wᶜ] p) (𝓝 (H p).toReal) := by
          rw [← EReal.tendsto_coe, hfin p hpZ]; exact hHt p
        have t2 : Tendsto (fun q => |h' q|) (𝓝[Wᶜ] p) atTop :=
          (hh't p hp).mono_left (nhdsWithin_mono p hsub)
        have t3 : Tendsto (fun q => |φ q|) (𝓝[Wᶜ] p) atTop :=
          t2.congr' ((heq' p).mono fun q hq => by rw [hq])
        exact not_tendsto_nhds_of_tendsto_atTop t3 _ t1.abs
      · intro p hp
        by_contra hpZ'
        have := hNe p
        have hca : ContinuousAt h' p := hh'c.continuousAt (hZ'c.isOpen_compl.mem_nhds hpZ')
        have t1 : Tendsto h' (𝓝[Wᶜ] p) (𝓝 (h' p)) := hca.tendsto.mono_left nhdsWithin_le_nhds
        have t2 : Tendsto φ (𝓝[Wᶜ] p) (𝓝 (h' p)) := t1.congr' (heq' p)
        have t3 : Tendsto (fun x => (φ x : EReal)) (𝓝[Wᶜ] p) (𝓝 ((h' p : ℝ) : EReal)) :=
          EReal.tendsto_coe.mpr t2
        have he := tendsto_nhds_unique (hHt p) t3
        have hp' : H p = ⊥ ∨ H p = ⊤ := hp
        rw [he] at hp'
        rcases hp' with e | e
        · exact EReal.coe_ne_bot _ e
        · exact EReal.coe_ne_top _ e
    refine ⟨hZeq, fun x hx => ?_⟩
    have hx' : x ∉ Z' := hZeq ▸ hx
    have := hNe x
    have c1 : ContinuousAt h' x := hh'c.continuousAt (hZ'c.isOpen_compl.mem_nhds hx')
    have c2 : ContinuousAt (fun x => (H x).toReal) x :=
      hcont.continuousAt (hZc.isOpen_compl.mem_nhds hx)
    have t1 := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Wᶜ))
    have t2 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Wᶜ))
    refine tendsto_nhds_unique_of_eventuallyEq t1 t2 ?_
    refine eventually_nhdsWithin_of_forall fun q hq => ?_
    rw [hh'e q hq]
    show φ q = (H q).toReal
    rw [hHe q hq]; exact (EReal.toReal_coe _).symm

theorem aux.{u} : type_of% @OMA.S_mo_309897.main.{u} := by
  intro X _ _ _ _ _ Zf Zg f g hf hg
  obtain ⟨hf1, hf2, hf3, -⟩ := hf
  obtain ⟨hg1, hg2, hg3, -⟩ := hg
  have hWc : IsClosed (Zf ∪ Zg) := hf1.union hg1
  have hWi : interior (Zf ∪ Zg) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hf1 hg2]; exact hf2
  have s1 : (Zf ∪ Zg)ᶜ ⊆ Zfᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
  have s2 : (Zf ∪ Zg)ᶜ ⊆ Zgᶜ := Set.compl_subset_compl.mpr Set.subset_union_right
  exact ⟨uniqueExt _ hWc hWi _ ((hf3.mono s1).add (hg3.mono s2)),
    uniqueExt _ hWc hWi _ ((hf3.mono s1).mul (hg3.mono s2))⟩

end OMA.W252

theorem OMA.solution : type_of% @OMA.S_mo_309897.main := OMA.W252.aux
