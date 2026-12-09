import OMAStatements.S_mo_336116

/-!
# Proof that the k-ifications of the compact-open topologies coincide on CGWH spaces

We prove `OMA.S_mo_336116.main` directly from first principles:
1. Weak Hausdorffness implies every continuous image `range u` of a compact Hausdorff space `K`
   in `X` is itself compact Hausdorff, so Strickland's and May's pre-`k`-ification topologies
   already coincide (`stricklandCompactOpen X Y = mayCompactOpen X Y`).
2. Whitehead's product lemma: for any compact Hausdorff space `Z` and compactly generated space `X`,
   the product `Z × X` is compactly generated.
3. For any compact Hausdorff `Z` and map `g : Z → C(X, Y)` continuous for `mayCompactOpen`,
   restricting to `range (Prod.snd ∘ p)` for any compact Hausdorff probe `p : K → Z × X` yields
   continuity of `uncurry g : Z × X → Y`, which by the generalized tube lemma gives continuity of
   `g` into `ContinuousMap.compactOpen`.
4. Passing to the `k`-ification `TopologicalSpace.compactlyGenerated` yields the equality.
-/

open TopologicalSpace Set Filter Topology

namespace OMA.P_mo_336116

open OMA.S_mo_336116

section Helpers

universe u

private lemma t1Space_of_weakHausdorff {X : Type u} [TopologicalSpace X]
    (hX : WeakHausdorff X) : T1Space X := by
  refine ⟨fun x => ?_⟩
  let u : C(ULift.{u} PUnit, X) := ContinuousMap.const (ULift.{u} PUnit) x
  have hcl := hX (ULift.{u} PUnit) u
  have hrange : Set.range u = {x} := by
    ext y
    simp [u, eq_comm]
  rwa [hrange] at hcl

private lemma t2Space_range_of_weakHausdorff {X K : Type u} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (hX : WeakHausdorff X) (u : C(K, X)) :
    T2Space (Set.range u) := by
  have : T1Space X := t1Space_of_weakHausdorff hX
  refine ⟨fun a b hab => ?_⟩
  have hne : (a : X) ≠ b := fun h => hab (Subtype.ext h)
  let F₁ : Set K := u ⁻¹' {(a : X)}
  let F₂ : Set K := u ⁻¹' {(b : X)}
  have hF₁ : IsClosed F₁ := isClosed_singleton.preimage u.continuous
  have hF₂ : IsClosed F₂ := isClosed_singleton.preimage u.continuous
  have hdisj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro k hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)
  rcases normal_separation hF₁ hF₂ hdisj with ⟨U₁, U₂, hU₁, hU₂, hFU₁, hFU₂, hU₁₂⟩
  have hcl₁ : IsClosed (u '' U₁ᶜ) := by
    let K₁ : Type u := ↑U₁ᶜ
    have hK₁_compact : IsCompact U₁ᶜ := hU₁.isClosed_compl.isCompact
    have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁_compact
    let u₁ : C(K₁, X) := u.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hrange₁ : Set.range u₁ = u '' U₁ᶜ := by
      ext y
      exact ⟨fun ⟨⟨x, hx⟩, hy⟩ => ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩
    rw [← hrange₁]
    exact hX K₁ u₁
  have hcl₂ : IsClosed (u '' U₂ᶜ) := by
    let K₂ : Type u := ↑U₂ᶜ
    have hK₂_compact : IsCompact U₂ᶜ := hU₂.isClosed_compl.isCompact
    have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂_compact
    let u₂ : C(K₂, X) := u.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hrange₂ : Set.range u₂ = u '' U₂ᶜ := by
      ext y
      exact ⟨fun ⟨⟨x, hx⟩, hy⟩ => ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩⟩
    rw [← hrange₂]
    exact hX K₂ u₂
  refine ⟨Subtype.val ⁻¹' (u '' U₁ᶜ)ᶜ, Subtype.val ⁻¹' (u '' U₂ᶜ)ᶜ,
    hcl₁.isOpen_compl.preimage continuous_subtype_val,
    hcl₂.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · rintro ⟨k, hk, heq⟩
    exact hk (hFU₁ heq)
  · rintro ⟨k, hk, heq⟩
    exact hk (hFU₂ heq)
  · rw [Set.disjoint_left]
    rintro ⟨y, k, rfl⟩ hy₁ hy₂
    have hk₁ : k ∈ U₁ := by
      by_contra hnot
      exact hy₁ ⟨k, hnot, rfl⟩
    have hk₂ : k ∈ U₂ := by
      by_contra hnot
      exact hy₂ ⟨k, hnot, rfl⟩
    exact Set.disjoint_left.mp hU₁₂ hk₁ hk₂

private lemma strickland_eq_may (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : WeakHausdorff X) :
    stricklandCompactOpen X Y = mayCompactOpen X Y := by
  refine le_antisymm ?_ ?_
  · refine le_generateFrom fun s hs => ?_
    rcases hs with ⟨K, U, hK, hT2, hU, rfl⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : T2Space K := hT2
    let u : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
    refine isOpen_generateFrom_of_mem ⟨K, inferInstance, inferInstance, inferInstance, u, U, hU, ?_⟩
    ext f
    simp [u, Set.MapsTo]
  · refine le_generateFrom fun s hs => ?_
    rcases hs with ⟨K, _, _, _, u, U, hU, rfl⟩
    have hT2 : T2Space (Set.range u) := t2Space_range_of_weakHausdorff hX u
    exact isOpen_generateFrom_of_mem ⟨Set.range u, U, isCompact_range u.continuous, hT2, hU, rfl⟩

private lemma compactlyGenerated_prod_left {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
    [CompactSpace Z] [T2Space Z] [CompactlyGeneratedSpace X] :
    CompactlyGeneratedSpace (Z × X) := by
  refine compactlyGeneratedSpace_of_isOpen fun W hW => ?_
  rw [isOpen_iff_mem_nhds]
  rintro ⟨z₀, x₀⟩ hzx₀
  have hslice : IsOpen { z : Z | (z, x₀) ∈ W } := by
    let f : Z → Z × X := fun z => (z, x₀)
    exact hW Z f (continuous_id.prodMk continuous_const)
  obtain ⟨N, hN_nhds, hN_closed, hN_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hslice.mem_nhds hzx₀)
  have hN_compact : IsCompact N := hN_closed.isCompact
  let A : Set X := { x : X | ∀ z ∈ N, (z, x) ∈ W }
  have hA_open : IsOpen A := by
    refine CompactlyGeneratedSpace.isOpen' fun K _ _ _ g hg => ?_
    have : CompactSpace N := isCompact_iff_compactSpace.mp hN_compact
    let h : ↑N × K → Z × X := fun nk => (nk.1.1, g nk.2)
    have h_open : IsOpen (h ⁻¹' W) :=
      hW (↑N × K) h ((continuous_subtype_val.comp continuous_fst).prodMk (hg.comp continuous_snd))
    rw [isOpen_iff_mem_nhds]
    intro k₀ hk₀
    have hsub : (Set.univ : Set ↑N) ×ˢ {k₀} ⊆ h ⁻¹' W := by
      rintro ⟨n, k⟩ ⟨_, rfl⟩
      exact hk₀ n.1 n.2
    obtain ⟨u, v, _, hv_open, hu_univ, hkv, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton h_open hsub
    refine mem_of_superset (hv_open.mem_nhds (hkv rfl)) ?_
    intro k hk z hz
    exact huv (⟨hu_univ (Set.mem_univ (⟨z, hz⟩ : ↑N)), hk⟩ : ((⟨z, hz⟩ : ↑N), k) ∈ u ×ˢ v)
  have hz₀_int : z₀ ∈ interior N := mem_interior_iff_mem_nhds.mpr hN_nhds
  have hx₀_A : x₀ ∈ A := fun z hz => hN_sub hz
  refine mem_of_superset ((isOpen_interior.prod hA_open).mem_nhds ⟨hz₀_int, hx₀_A⟩) ?_
  rintro ⟨z, x⟩ ⟨hz, hx⟩
  exact hx z (interior_subset hz)

private lemma continuous_uncurry_of_continuous_may {Z X Y : Type u}
    [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Z] [T2Space Z] (hX_wh : WeakHausdorff X) [CompactlyGeneratedSpace X]
    (g : Z → C(X, Y))
    (hg : @Continuous Z C(X, Y) _ (mayCompactOpen X Y) g) :
    Continuous (fun p : Z × X => g p.1 p.2) := by
  have : CompactlyGeneratedSpace (Z × X) := compactlyGenerated_prod_left
  refine continuous_from_compactlyGeneratedSpace _ fun K _ _ _ p hp => ?_
  let u : C(K, X) := ⟨Prod.snd ∘ p, continuous_snd.comp hp⟩
  let K₀ : Type u := Set.range u
  have hK₀_compact : IsCompact (Set.range u) := isCompact_range u.continuous
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_compact
  have : T2Space K₀ := t2Space_range_of_weakHausdorff hX_wh u
  let res : C(X, Y) → C(K₀, Y) := fun f => f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hres_cont : Continuous[mayCompactOpen X Y, ContinuousMap.compactOpen] res := by
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨S, hS_compact, U, hU_open, rfl⟩
    have hS_img_compact : IsCompact (Subtype.val '' S) := hS_compact.image continuous_subtype_val
    have hS_img_t2 : T2Space ↑(Subtype.val '' S) := by
      let toK₀ : ↑(Subtype.val '' S) → K₀ := fun ⟨x, hx⟩ =>
        ⟨x, by rcases hx with ⟨y, _, rfl⟩; exact y.2⟩
      exact T2Space.of_injective_continuous (f := toK₀)
        (fun a b h => Subtype.ext (congrArg (fun x : K₀ => (x : X)) h))
        (Continuous.subtype_mk continuous_subtype_val _)
    have heq : res ⁻¹' { h : C(K₀, Y) | Set.MapsTo h S U } =
        { f : C(X, Y) | Set.MapsTo f (Subtype.val '' S) U } := by
      ext f
      exact ⟨fun h _ ⟨y, hy, hyx⟩ => hyx ▸ h hy, fun h y hy => h ⟨y, hy, rfl⟩⟩
    rw [heq]
    exact @isOpen_generateFrom_of_mem C(X, Y) _ _
      ⟨Subtype.val '' S, U, hS_img_compact, hS_img_t2, hU_open, rfl⟩
  have hg₀_cont : Continuous (res ∘ g) := by
    rw [@continuous_def]
    intro U hU
    exact @IsOpen.preimage _ _ _ (mayCompactOpen X Y) g hg _
      (@IsOpen.preimage _ _ (mayCompactOpen X Y) ContinuousMap.compactOpen res hres_cont U hU)
  have heval_cont : Continuous (fun q : Z × K₀ => (res (g q.1)) q.2) :=
    ContinuousEval.continuous_eval.comp ((hg₀_cont.comp continuous_fst).prodMk continuous_snd)
  have hq_cont : Continuous (fun k : K => ((p k).1, (⟨u k, k, rfl⟩ : K₀))) :=
    (continuous_fst.comp hp).prodMk (Continuous.subtype_mk u.continuous _)
  exact heval_cont.comp hq_cont

private lemma continuous_compactOpen_of_continuous_may {Z X Y : Type u}
    [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Z] [T2Space Z] (hX_wh : WeakHausdorff X) [CompactlyGeneratedSpace X]
    (g : Z → C(X, Y))
    (hg : @Continuous Z C(X, Y) _ (mayCompactOpen X Y) g) :
    @Continuous Z C(X, Y) _ ContinuousMap.compactOpen g := by
  have huncurry : Continuous (fun p : Z × X => g p.1 p.2) :=
    continuous_uncurry_of_continuous_may hX_wh g hg
  refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  have hsub : ({z₀} : Set Z) ×ˢ K ⊆ (fun p : Z × X => g p.1 p.2) ⁻¹' U := by
    rintro ⟨z, x⟩ ⟨rfl, hx⟩
    exact hz₀ hx
  obtain ⟨V, W, hV_open, _, hz₀V, hKW, hVU⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage huncurry) hsub
  refine mem_of_superset (hV_open.mem_nhds (hz₀V rfl)) ?_
  intro z hz x hx
  exact hVU (⟨hz, hKW hx⟩ : (z, x) ∈ V ×ˢ W)

private lemma compactlyGenerated_mono {M : Type u} {t₁ t₂ : TopologicalSpace M} (h : t₁ ≤ t₂) :
    @TopologicalSpace.compactlyGenerated.{u, u} M t₁ ≤
      @TopologicalSpace.compactlyGenerated.{u, u} M t₂ := by
  rw [← @continuous_id_iff_le M
    (@TopologicalSpace.compactlyGenerated.{u, u} M t₁)
    (@TopologicalSpace.compactlyGenerated.{u, u} M t₂)]
  refine @continuous_from_compactlyGenerated.{u, u} M M t₁
    (@TopologicalSpace.compactlyGenerated.{u, u} M t₂) id fun S g => ?_
  have hg₂ : @Continuous S M _ t₂ g := by
    rw [@continuous_def]
    intro U hU
    exact @IsOpen.preimage S M _ t₁ g (@ContinuousMap.continuous S M _ t₁ g) U (h U hU)
  let g₂ : @ContinuousMap S M _ t₂ := ⟨g, hg₂⟩
  let f : (Σ (i : (T : CompHaus.{u}) × @ContinuousMap T M _ t₂), i.fst) → M :=
    fun ⟨⟨_, i⟩, s⟩ => i s
  have hf : ∀ (i : (T : CompHaus.{u}) × @ContinuousMap T M _ t₂),
      Continuous[inferInstance, @TopologicalSpace.compactlyGenerated.{u, u} M t₂]
        (fun a => f ⟨i, a⟩) := by
    rw [← @continuous_sigma_iff]
    exact continuous_coinduced_rng
  exact hf ⟨S, g₂⟩

private lemma may_le_compactOpen_le {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    (ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) ≤ mayCompactOpen X Y := by
  refine le_generateFrom fun s hs => ?_
  rcases hs with ⟨K, U, hK, _, hU, rfl⟩
  exact ContinuousMap.isOpen_setOfPred_mapsTo hK hU

end Helpers

theorem main_impl :
    ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y],
      WeakHausdorff X → CompactlyGeneratedSpace X →
      WeakHausdorff Y → CompactlyGeneratedSpace Y →
      @TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) (stricklandCompactOpen X Y) =
        @TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) (mayCompactOpen X Y) ∧
      @TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) (mayCompactOpen X Y) =
        @TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) ContinuousMap.compactOpen := by
  intro X Y _ _ hX_wh hX_cg _ _
  constructor
  · rw [strickland_eq_may X Y hX_wh]
  · refine le_antisymm ?_ (compactlyGenerated_mono may_le_compactOpen_le)
    rw [← @continuous_id_iff_le C(X, Y)
      (@TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) (mayCompactOpen X Y))
      (@TopologicalSpace.compactlyGenerated.{u, u} C(X, Y) ContinuousMap.compactOpen)]
    refine @continuous_from_compactlyGenerated.{u, u} C(X, Y) C(X, Y)
      (mayCompactOpen X Y) (@TopologicalSpace.compactlyGenerated.{u, u} C(X, Y)
        ContinuousMap.compactOpen) id fun S g => ?_
    have hg_co : Continuous[inferInstance, ContinuousMap.compactOpen] g :=
      continuous_compactOpen_of_continuous_may hX_wh g
        (@ContinuousMap.continuous S C(X, Y) _ (mayCompactOpen X Y) g)
    let g_co : @ContinuousMap S C(X, Y) _ ContinuousMap.compactOpen := ⟨g, hg_co⟩
    let f : (Σ (i : (T : CompHaus.{u}) ×
        @ContinuousMap T C(X, Y) _ ContinuousMap.compactOpen), i.fst) → C(X, Y) :=
      fun ⟨⟨_, i⟩, s⟩ => i s
    have hf : ∀ (i : (T : CompHaus.{u}) ×
        @ContinuousMap T C(X, Y) _ ContinuousMap.compactOpen),
        Continuous[inferInstance, @TopologicalSpace.compactlyGenerated.{u, u} C(X, Y)
          ContinuousMap.compactOpen] (fun a => f ⟨i, a⟩) := by
      rw [← @continuous_sigma_iff]
      exact continuous_coinduced_rng
    exact hf ⟨S, g_co⟩

end OMA.P_mo_336116

theorem OMA.solution : type_of% @OMA.S_mo_336116.main :=
  OMA.P_mo_336116.main_impl
