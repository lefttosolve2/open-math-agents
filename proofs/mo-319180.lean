import OMAStatements.S_mo_319180
import Mathlib

namespace OMA.MO319180

open Filter Topology Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Properness of `f` from the set `U` to the set `V`, in terms of ultrafilters. -/
def PropOn (f : X → Y) (U : Set X) (V : Set Y) : Prop :=
  ∀ (𝒰 : Ultrafilter X) (y : Y), U ∈ 𝒰 → y ∈ V → Tendsto f 𝒰 (𝓝 y) →
    ∃ x ∈ U, f x = y ∧ (𝒰 : Filter X) ≤ 𝓝 x

lemma propOn_of_proper (f : X → Y) (U : Set X) (V : Set Y) (h : MapsTo f U V)
    (hp : IsProperMap (MapsTo.restrict f U V h)) : PropOn f U V := by
  intro 𝒰 y hU hy ht
  have : NeBot (comap (Subtype.val : U → X) 𝒰) := by
    rw [comap_neBot_iff]
    intro t ht'
    obtain ⟨a, ha⟩ := (𝒰 : Filter X).nonempty_of_mem (inter_mem ht' hU)
    exact ⟨⟨a, ha.2⟩, ha.1⟩
  let 𝒰' : Ultrafilter U := Ultrafilter.of (comap Subtype.val 𝒰)
  have h1 : map Subtype.val (𝒰' : Filter U) ≤ 𝒰 :=
    (map_mono (Ultrafilter.of_le _)).trans map_comap_le
  have h2 : map (Subtype.val : U → X) (𝒰' : Filter U) = 𝒰 := 𝒰.unique h1
  have h3 : Tendsto (MapsTo.restrict f U V h) 𝒰' (𝓝 ⟨y, hy⟩) := by
    rw [nhds_subtype_eq_comap, tendsto_comap_iff]
    have : (Subtype.val ∘ MapsTo.restrict f U V h) = f ∘ Subtype.val := rfl
    rw [this, ← tendsto_map'_iff, h2]
    exact ht
  obtain ⟨x', hx', hle⟩ := (isProperMap_iff_ultrafilter.mp hp).2 h3
  refine ⟨x'.1, x'.2, congrArg Subtype.val hx', ?_⟩
  rw [← h2]
  exact (map_mono hle).trans continuous_subtype_val.continuousAt

lemma tube (f : X → Y) {N : Set X} {V : Set Y} {y : Y} (hP : PropOn f N V) (hy : y ∈ V)
    (O : Set X) (hO : IsOpen O) (hK : f ⁻¹' {y} ⊆ O) : ∃ V' ∈ 𝓝 y, N ∩ f ⁻¹' V' ⊆ O := by
  have hmem : O ∈ comap f (𝓝 y) ⊓ 𝓟 N := by
    rw [mem_iff_ultrafilter]
    intro g hg
    have hg1 : Tendsto f g (𝓝 y) := tendsto_iff_comap.mpr (hg.trans inf_le_left)
    have hg2 : N ∈ g := (hg.trans inf_le_right) (mem_principal_self N)
    obtain ⟨k, _, hk, hle⟩ := hP g y hg2 hy hg1
    exact hle (hO.mem_nhds (hK (mem_preimage.mpr (mem_singleton_iff.mpr hk))))
  rw [mem_inf_principal, mem_comap] at hmem
  obtain ⟨V', hV', hsub⟩ := hmem
  exact ⟨V', hV', fun z hz => hsub hz.2 hz.1⟩

theorem key (f : X → Y) (hf : Continuous f) (hs : IsSeparatedMap f)
    (hl : OMA.S_mo_319180.LocallyUniversallyClosed f) (hc : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (C : Set X) (hC : IsClosed C) :
    IsClosed {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  -- Step 1: a neighbourhood `N` of the fibre through `x` on which `f` is proper over `V`.
  obtain ⟨N, V, hV, hKN, hP⟩ : ∃ (N : Set X) (V : Set Y), V ∈ 𝓝 (f x) ∧
      f ⁻¹' {f x} ⊆ interior N ∧ PropOn f N V := by
    choose U V' hm hU _ hV' hp using fun k => hl k univ isOpen_univ (mem_univ k)
    obtain ⟨t, ht, hcov⟩ := (hc (f x)).elim_nhds_subcover (fun k => interior (U k))
      (fun k _ => interior_mem_nhds.mpr (hU k))
    refine ⟨⋃ k ∈ (t : Set X), U k, ⋂ k ∈ t, V' k, ?_, ?_, ?_⟩
    · rw [biInter_finset_mem]
      intro k hk
      have hk' : f k = f x := by simpa using ht k hk
      rw [← hk']
      exact hV' k
    · refine hcov.trans (interior_maximal ?_ (isOpen_biUnion fun k _ => isOpen_interior))
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨k, hk, hz⟩ := hz
      exact mem_biUnion (Finset.mem_coe.mpr hk) (interior_subset hz)
    · intro 𝒰 y' hN hy' ht'
      obtain ⟨k, hk, hUk⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).mp hN
      have hy'k : y' ∈ V' k := by
        simp only [mem_iInter] at hy'
        exact hy' k (Finset.mem_coe.mp hk)
      obtain ⟨x', hx', hfx', hle⟩ := propOn_of_proper f (U k) (V' k) (hm k) (hp k) 𝒰 y' hUk hy'k ht'
      exact ⟨x', mem_biUnion hk hx', hfx', hle⟩
  have hyV : f x ∈ V := mem_of_mem_nhds hV
  -- Step 2: over a smaller neighbourhood `V₀` of `f x`, the set `N` is relatively clopen.
  obtain ⟨V₁, hV₁, hsub₁⟩ := tube f hP hyV (interior N) isOpen_interior hKN
  have hV₀ : V₁ ∩ V ∈ 𝓝 (f x) := inter_mem hV₁ hV
  have hN'O : N ∩ f ⁻¹' (V₁ ∩ V) ⊆ interior N := fun z hz => hsub₁ ⟨hz.1, hz.2.1⟩
  have claimB : ∀ z, f z ∈ V₁ ∩ V → z ∈ closure (N ∩ f ⁻¹' (V₁ ∩ V)) → z ∈ N ∩ f ⁻¹' (V₁ ∩ V) := by
    intro z hz hzc
    obtain ⟨g, hg, hgz⟩ := mem_closure_iff_ultrafilter.mp hzc
    have hgt : Tendsto f g (𝓝 (f z)) := (hf.tendsto z).mono_left hgz
    have hgN : N ∈ g := mem_of_superset hg inter_subset_left
    obtain ⟨k, hkN, hk, hgk⟩ := hP g (f z) hgN hz.2 hgt
    have hkz : k = z := by
      by_contra hne
      have hd := (isSeparatedMap_iff_disjoint_nhds.mp hs) k z hk hne
      have hbot := hd hgk hgz
      exact g.neBot.ne (le_bot_iff.mp hbot)
    rw [← hkz]
    exact ⟨hkN, by rw [mem_preimage, hk]; exact hz⟩
  have claimQ : ∀ Q : Set X, IsPreconnected Q → (∀ q ∈ Q, f q ∈ V₁ ∩ V) →
      (Q ∩ (N ∩ f ⁻¹' (V₁ ∩ V))).Nonempty → Q ⊆ N ∩ f ⁻¹' (V₁ ∩ V) := by
    intro Q hQ hQV hne q hq
    by_contra hqn
    have hqc : q ∉ closure (N ∩ f ⁻¹' (V₁ ∩ V)) := fun h => hqn (claimB q (hQV q hq) h)
    have hcover : Q ⊆ interior N ∪ (closure (N ∩ f ⁻¹' (V₁ ∩ V)))ᶜ := by
      intro a ha
      by_cases hac : a ∈ closure (N ∩ f ⁻¹' (V₁ ∩ V))
      · exact Or.inl (hN'O (claimB a (hQV a ha) hac))
      · exact Or.inr hac
    obtain ⟨b, hbQ, hbN'⟩ := hne
    obtain ⟨a, haQ, haI, haC⟩ := hQ (interior N) (closure (N ∩ f ⁻¹' (V₁ ∩ V)))ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hcover ⟨b, hbQ, hN'O hbN'⟩ ⟨q, hq, hqc⟩
    exact haC (subset_closure ⟨interior_subset haI, hQV a haQ⟩)
  -- Step 3: an ultrafilter on the saturated set converging to `x`, and the chosen points of `C`.
  obtain ⟨𝒰, hSU, hUx⟩ := mem_closure_iff_ultrafilter.mp hx
  have hch : ∀ s : X, ∃ c : X,
      s ∈ {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c} →
      (c ∈ C ∧ f c = f s ∧ s ∈ connectedComponentIn (f ⁻¹' {f c}) c) := by
    intro s
    by_cases h : s ∈ {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c}
    · obtain ⟨c, h1, h2, h3⟩ := h
      exact ⟨c, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨s, fun h' => absurd h' h⟩
  choose c hcs using hch
  have hQpre : ∀ s, IsPreconnected (connectedComponentIn (f ⁻¹' {f (c s)}) (c s)) :=
    fun s => isPreconnected_connectedComponentIn
  have hQc : ∀ s, c s ∈ connectedComponentIn (f ⁻¹' {f (c s)}) (c s) :=
    fun s => mem_connectedComponentIn (mem_preimage.mpr (mem_singleton_iff.mpr rfl))
  have hQf : ∀ s, s ∈ {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c} →
      ∀ q ∈ connectedComponentIn (f ⁻¹' {f (c s)}) (c s), f q = f s := by
    intro s hs' q hq
    have h1 : f q = f (c s) := by simpa using connectedComponentIn_subset _ _ hq
    rw [h1]
    exact (hcs s hs').2.1
  have hN'U : N ∩ f ⁻¹' (V₁ ∩ V) ∈ 𝒰 := by
    apply hUx
    have hxI : interior N ∈ 𝓝 x :=
      isOpen_interior.mem_nhds (hKN (mem_preimage.mpr (mem_singleton_iff.mpr rfl)))
    exact mem_of_superset (inter_mem hxI (hf.continuousAt.preimage_mem_nhds hV₀))
      (fun z hz => ⟨interior_subset hz.1, hz.2⟩)
  have hQN' : ∀ s, s ∈ {x : X | ∃ c ∈ C, f c = f x ∧ x ∈ connectedComponentIn (f ⁻¹' {f c}) c} →
      s ∈ N ∩ f ⁻¹' (V₁ ∩ V) →
      connectedComponentIn (f ⁻¹' {f (c s)}) (c s) ⊆ N ∩ f ⁻¹' (V₁ ∩ V) := by
    intro s hs' hsN'
    apply claimQ _ (hQpre s)
    · intro q hq
      rw [hQf s hs' q hq]
      exact hsN'.2
    · exact ⟨s, (hcs s hs').2.2, hsN'⟩
  have hWN : N ∈ 𝒰.map c := Ultrafilter.mem_map.mpr
    (mem_of_superset (inter_mem hSU hN'U) (fun s hs' => (hQN' s hs'.1 hs'.2 (hQc s)).1))
  have hWC : C ∈ 𝒰.map c := Ultrafilter.mem_map.mpr
    (mem_of_superset hSU (fun s hs' => (hcs s hs').1))
  have hWt : Tendsto f (𝒰.map c) (𝓝 (f x)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have h0 : Tendsto f 𝒰 (𝓝 (f x)) := (hf.tendsto x).mono_left hUx
    refine h0.congr' ?_
    exact mem_of_superset hSU (fun s hs' => ((hcs s hs').2.1).symm)
  obtain ⟨c', hcN, hcy, hWc⟩ := hP (𝒰.map c) (f x) hWN hyV hWt
  have hcC : c' ∈ C := isClosed_iff_ultrafilter.mp hC c' (𝒰.map c) hWc hWC
  refine ⟨c', hcC, hcy, ?_⟩
  by_contra hnot
  rw [hcy] at hnot
  -- Step 4: separate the component of `c'` from `x` inside the compact Hausdorff fibre.
  have hxK : x ∈ f ⁻¹' {f x} := mem_preimage.mpr (mem_singleton_iff.mpr rfl)
  have hcK : c' ∈ f ⁻¹' {f x} := mem_preimage.mpr (mem_singleton_iff.mpr hcy)
  have fib : ∀ a : (f ⁻¹' {f x} : Set X), f a.1 = f x := fun a => mem_singleton_iff.mp (mem_preimage.mp a.2)
  rw [connectedComponentIn_eq_image hcK] at hnot
  have : CompactSpace (f ⁻¹' {f x} : Set X) := isCompact_iff_compactSpace.mp (hc (f x))
  have : T2Space (f ⁻¹' {f x} : Set X) := ⟨fun a b hab => by
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
      hs a.1 b.1 ((fib a).trans (fib b).symm) (fun h => hab (Subtype.ext h))
    exact ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v, hu.preimage continuous_subtype_val,
      hv.preimage continuous_subtype_val, hau, hbv, huv.preimage _⟩⟩
  have hx' : (⟨x, hxK⟩ : (f ⁻¹' {f x} : Set X)) ∉ connectedComponent ⟨c', hcK⟩ :=
    fun h => hnot ⟨_, h, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen] at hx'
  simp only [mem_iInter, not_forall] at hx'
  obtain ⟨⟨s, hsclopen, hcs'⟩, hxs⟩ := hx'
  have hPc : IsCompact (Subtype.val '' s) :=
    (hsclopen.isClosed.isCompact).image continuous_subtype_val
  have hP'c : IsCompact (Subtype.val '' sᶜ) :=
    (hsclopen.compl.isClosed.isCompact).image continuous_subtype_val
  have hdisj : Disjoint (𝓝ˢ (Subtype.val '' s)) (𝓝ˢ (Subtype.val '' sᶜ)) := by
    rw [hPc.disjoint_nhdsSet_left]
    intro p hp
    rw [hP'c.disjoint_nhdsSet_right]
    intro p' hp'
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hp'
    refine isSeparatedMap_iff_disjoint_nhds.mp hs a.1 b.1 ((fib a).trans (fib b).symm) ?_
    intro h
    have hab : a = b := Subtype.ext h
    exact hb (hab ▸ ha)
  obtain ⟨G, G', hG, hG', hPG, hP'G', hGG'⟩ := separatedNhds_iff_disjoint.mpr hdisj
  have hKG : f ⁻¹' {f x} ⊆ G ∪ G' := by
    intro k hk
    by_cases h : (⟨k, hk⟩ : (f ⁻¹' {f x} : Set X)) ∈ s
    · exact Or.inl (hPG ⟨_, h, rfl⟩)
    · exact Or.inr (hP'G' ⟨_, h, rfl⟩)
  obtain ⟨V₂, hV₂, hsub₂⟩ := tube f hP hyV (G ∪ G') (hG.union hG') hKG
  have hxG' : x ∈ G' := hP'G' ⟨⟨x, hxK⟩, hxs, rfl⟩
  have hcG : c' ∈ G := hPG ⟨⟨c', hcK⟩, hcs', rfl⟩
  have hWG' : G' ∈ 𝒰.map c := by
    refine Ultrafilter.mem_map.mpr (mem_of_superset (inter_mem (inter_mem hSU hN'U)
      (hUx (inter_mem (hG'.mem_nhds hxG') (hf.continuousAt.preimage_mem_nhds hV₂)))) ?_)
    rintro s ⟨⟨hsS, hsN'⟩, hsG', hsV₂⟩
    have h1 := hQN' s hsS hsN'
    have h2 : connectedComponentIn (f ⁻¹' {f (c s)}) (c s) ⊆ G ∪ G' := by
      intro q hq
      refine hsub₂ ⟨(h1 hq).1, ?_⟩
      rw [mem_preimage, hQf s hsS q hq]
      exact hsV₂
    rcases (hQpre s).subset_or_subset hG hG' hGG' h2 with h | h
    · exact (Set.disjoint_left.mp hGG' (h (hcs s hsS).2.2) hsG').elim
    · exact h (hQc s)
  have hWG : G ∈ 𝒰.map c := hWc (hG.mem_nhds hcG)
  have hempty := inter_mem hWG hWG'
  rw [hGG'.inter_eq] at hempty
  exact (𝒰.map c).neBot.ne (empty_mem_iff_bot.mp hempty)

open OMA.S_mo_319180 in
lemma luc_fst : LocallyUniversallyClosed (Prod.fst : ℝ × ℝ → ℝ) := by
  intro x W hW hx
  obtain ⟨U, hU, hUW, hUc⟩ := local_compact_nhds (hW.mem_nhds hx)
  refine ⟨U, univ, mapsTo_univ _ _, hU, hUW, univ_mem, ?_⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  exact Continuous.isProperMap (Continuous.restrict (mapsTo_univ _ _) continuous_fst)

open OMA.S_mo_319180 in
lemma not_closed : ¬ PiClosed (Prod.fst : ℝ × ℝ → ℝ) := by
  intro h
  have hC : IsClosed {p : ℝ × ℝ | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have hcl := h _ hC
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Sat Prod.fst {p : ℝ × ℝ | p.1 * p.2 = 1} := by
    apply hcl.mem_of_tendsto (f := fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1), (0 : ℝ))) (b := atTop)
    · exact (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
    · refine Eventually.of_forall (fun n => ?_)
      refine ⟨(1 / ((n : ℝ) + 1), (n : ℝ) + 1), ?_, rfl, ?_⟩
      · show 1 / ((n : ℝ) + 1) * ((n : ℝ) + 1) = 1
        field_simp
      · have hpre : IsPreconnected (Prod.fst ⁻¹' {1 / ((n : ℝ) + 1)} : Set (ℝ × ℝ)) := by
          have he : (Prod.fst ⁻¹' {1 / ((n : ℝ) + 1)} : Set (ℝ × ℝ)) =
              {1 / ((n : ℝ) + 1)} ×ˢ univ := by
            ext p; simp
          rw [he]
          exact isPreconnected_singleton.prod isPreconnected_univ
        exact hpre.subset_connectedComponentIn (by simp) subset_rfl (by simp)
  obtain ⟨c, hc, hc1, -⟩ := h0
  have h1 : c.1 * c.2 = 1 := hc
  have h2 : c.1 = 0 := hc1
  rw [h2] at h1
  simp at h1

end OMA.MO319180

theorem OMA.solution : type_of% @OMA.S_mo_319180.main := by
  refine ⟨fun X Y _ _ f hf hs hl hc C hC => OMA.MO319180.key f hf hs hl hc C hC, fun h => ?_⟩
  exact OMA.MO319180.not_closed (h (ℝ × ℝ) ℝ Prod.fst continuous_fst
    (T2Space.isSeparatedMap _) OMA.MO319180.luc_fst)
