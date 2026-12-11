import OMAStatements.S_mo_343781

/-!
# Proof of MathOverflow 343781 in `kTop_*`

For reduced `Γ`-spaces `S, T : Γᵒᵖ → kTop_*` and `R := prolongGamma T S` (`r₊ ↦ T̂(S(r₊))`),
we construct an explicit natural pointed homeomorphism `R̂(X) ≃ₜ* T̂(Ŝ(X))`:
- Forward map: `[r, [s, t, u], x] ↦ [s, t, fun i => [r, u i, x]]`.
- Inverse map: `[s, t, fun i => [r i, u i, x i]] ↦ [∑ r i, [s, t, fun i => (ι_i)_*(u i)], paste x]`.

Well-definedness uses reducedness `Subsingleton (S.obj 0)` to drop basepoint blocks and coproduct
inclusions / reindexing morphisms for the coend relation; mutual inverses follow from coproduct
inclusions and the fold morphism; continuity in both directions follows from the fact that finite
`k`-products preserve quotient maps and distribute over disjoint unions in `kTop`.
-/

namespace MO343781Proof

open OMA.S_mo_343781 TopologicalSpace Topology

/-! ### Part 1: Compactly generated (`kTop`) product and quotient lemmas -/

private structure TS (α : Type) where
  t : TopologicalSpace α

private lemma cmap_cont {A B : Type} {tA : TopologicalSpace A} {tB : TopologicalSpace B}
    (γ : @ContinuousMap A B tA tB) : @Continuous A B tA tB γ :=
  γ.2

private lemma isQuot_cont {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (hf : @IsQuotientMap X Y tX tY f) : @Continuous X Y tX tY f :=
  hf.continuous

private lemma isQuot_comp {X Y Z : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {tZ : TopologicalSpace Z} {f : X → Y} {g : Y → Z}
    (hg : @IsQuotientMap Y Z tY tZ g) (hf : @IsQuotientMap X Y tX tY f) :
    @IsQuotientMap X Z tX tZ (g ∘ f) :=
  hg.comp hf

private lemma homeo_isQuot {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    (e : X ≃ Y) (hf : @Continuous X Y tX tY e) (hg : @Continuous Y X tY tX e.symm) :
    @IsQuotientMap X Y tX tY e :=
  (@Homeomorph.mk X Y tX tY e hf hg).isQuotientMap

private lemma kTop_le (α : Type) (t : TopologicalSpace α) : kTop α t ≤ t := by
  simp only [kTop, TopologicalSpace.compactlyGenerated, ← continuous_iff_coinduced_le,
    continuous_sigma_iff, Sigma.forall]
  exact fun _ g => g.2

private lemma cont_le_rng {X Y : Type} {tX : TopologicalSpace X} {t₁ t₂ : TopologicalSpace Y}
    (h : t₁ ≤ t₂) {f : X → Y} (hf : @Continuous X Y tX t₁ f) : @Continuous X Y tX t₂ f :=
  continuous_le_rng h hf

private lemma continuous_to_kTop {X Y : Type} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    [CompactlyGeneratedSpace X] {f : X → Y} (hf : Continuous f) :
    @Continuous X Y tX (kTop Y tY) f :=
  continuous_le_dom UCompactlyGeneratedSpace.le_compactlyGenerated (kTopContinuous hf)

private lemma continuous_from_compHaus_kTop_iff {K Y : Type} [tK : TopologicalSpace K]
    [CompactSpace K] [T2Space K] [tY : TopologicalSpace Y] {f : K → Y} :
    @Continuous K Y tK (kTop Y tY) f ↔ Continuous f :=
  ⟨fun hf => cont_le_rng (kTop_le Y tY) hf, fun hf => continuous_to_kTop hf⟩

private lemma kTop_cg (α : Type) (t : TopologicalSpace α) :
    @CompactlyGeneratedSpace α (kTop α t) :=
  kTopCG α t

private lemma isQuotientMap_compHausCover (X : Type) [tX : TopologicalSpace X]
    [CompactlyGeneratedSpace X] :
    IsQuotientMap
      (fun p : (Σ i : (S : CompHaus.{0}) × C(S, X), i.fst) => p.1.2 p.2) :=
  ⟨⟨eq_compactlyGenerated⟩,
    fun x => ⟨⟨⟨CompHaus.of PUnit, ContinuousMap.const _ x⟩, PUnit.unit⟩, rfl⟩⟩

private lemma cont_comp {X : Type*} {Y : Type*} {Z : Type*}
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y} {tZ : TopologicalSpace Z}
    {g : Y → Z} {f : X → Y}
    (hg : @Continuous Y Z tY tZ g) (hf : @Continuous X Y tX tY f) :
    @Continuous X Z tX tZ (g ∘ f) :=
  ⟨fun s hs => hf.1 _ (hg.1 s hs)⟩

private lemma cont_prodMk {X Y Z : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {tZ : TopologicalSpace Z} {f : X → Y} {g : X → Z}
    (hf : @Continuous X Y tX tY f) (hg : @Continuous X Z tX tZ g) :
    @Continuous X (Y × Z) tX (@instTopologicalSpaceProd Y Z tY tZ) (fun x => (f x, g x)) :=
  letI : TopologicalSpace X := tX
  letI : TopologicalSpace Y := tY
  letI : TopologicalSpace Z := tZ
  hf.prodMk hg

private lemma compHaus_locallyCompact (K : CompHaus.{0}) : LocallyCompactSpace K :=
  ⟨fun x s hs => by
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
    have hKc : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
    have hsep : ∀ y ∈ Uᶜ, ∃ V W : Set K, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ y ∈ W ∧ Disjoint V W :=
      fun y hy => t2_separation (fun hxy => hy (hxy ▸ hxU))
    choose V W hVo hWo hxV hyW hVW using hsep
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : ↥(Uᶜ) => W y.1 y.2)
      (fun y => hWo y.1 y.2) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW y hy⟩)
    let V₀ : Set K := ⋂ y ∈ t, V y.1 y.2
    let W₀ : Set K := ⋃ y ∈ t, W y.1 y.2
    have hV₀o : IsOpen V₀ := isOpen_biInter_finset fun y _ => hVo y.1 y.2
    have hW₀o : IsOpen W₀ := isOpen_biUnion fun y _ => hWo y.1 y.2
    have hxV₀ : x ∈ V₀ := Set.mem_iInter₂.mpr fun y _ => hxV y.1 y.2
    have hUcomplW0 : Uᶜ ⊆ W₀ := ht
    have hdisj : Disjoint V₀ W₀ := Set.disjoint_iUnion₂_right.mpr fun y hy =>
      (hVW y.1 y.2).mono_left (Set.biInter_subset_of_mem hy)
    have hsub : W₀ᶜ ⊆ s := fun z hz => by
      by_contra hzs
      exact hz (hUcomplW0 (fun hzU => hzs (hUs hzU)))
    exact ⟨W₀ᶜ, Filter.mem_of_superset (hV₀o.mem_nhds hxV₀) hdisj.subset_compl_right,
      hsub, hW₀o.isClosed_compl.isCompact⟩⟩

private lemma isQuot_cont_iff {A B C : Type} {tA : TopologicalSpace A}
    {tB : TopologicalSpace B} {tC : TopologicalSpace C} {f : A → B} {g : B → C}
    (hf : @IsQuotientMap A B tA tB f) :
    @Continuous B C tB tC g ↔ @Continuous A C tA tC (g ∘ f) :=
  letI : TopologicalSpace A := tA
  letI : TopologicalSpace B := tB
  letI : TopologicalSpace C := tC
  hf.continuous_iff

private lemma continuous_prod_compHaus_to_kTop (X K : Type) [tX : TopologicalSpace X]
    [CompactlyGeneratedSpace X] [tK : TopologicalSpace K] [CompactSpace K] [T2Space K] :
    @Continuous (X × K) (X × K) instTopologicalSpaceProd
      (kTop (X × K) instTopologicalSpaceProd) id := by
  let tProd := @instTopologicalSpaceProd X K tX tK
  let tKProd := kTop (X × K) tProd
  let I := (S : CompHaus.{0}) × C(S, X)
  let ev : (Σ i : I, i.fst) → X := fun p => p.1.2 p.2
  have hq := isQuotientMap_compHausCover X
  refine @Topology.IsQuotientMap.continuous_lift_prod_left
    (Σ i : I, i.fst) X K (X × K) inferInstance tX tK tKProd
    inferInstance ev hq id ?_
  have hopen : ∀ i : I, IsOpen (Set.range (@Sigma.mk I (fun j => j.fst) i) ×ˢ (Set.univ : Set K)) :=
    fun i => isOpen_range_sigmaMk.prod isOpen_univ
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨i, a⟩, k⟩
  have hmem : (⟨i, a⟩, k) ∈ Set.range (@Sigma.mk I (fun j => j.fst) i) ×ˢ (Set.univ : Set K) :=
    ⟨⟨a, rfl⟩, trivial⟩
  let g : i.fst × K → X × K := fun p => (i.2 p.1, p.2)
  have hg : @Continuous (i.fst × K) (X × K) (@instTopologicalSpaceProd _ _ inferInstance tK)
      tKProd g :=
    (@continuous_from_compHaus_kTop_iff (i.fst × K) (X × K)
      (@instTopologicalSpaceProd _ _ inferInstance tK) _ _ tProd g).mpr
      (i.2.2.prodMap continuous_id)
  have hfst_open : IsOpen (Set.range (@Sigma.mk I (fun j => j.fst) i)) := isOpen_range_sigmaMk
  have hsub : ContinuousOn (fun p : (Σ j : I, j.fst) × K => (ev p.1, p.2))
      (Set.range (@Sigma.mk I (fun j => j.fst) i) ×ˢ Set.univ) := by
    let e : i.fst ≃ₜ Set.range (@Sigma.mk I (fun j => j.fst) i) :=
      (@Topology.IsOpenEmbedding.sigmaMk I (fun j => j.fst)
        (fun _ => inferInstance) i).isEmbedding.toHomeomorph
    let eK : (Set.range (@Sigma.mk I (fun j => j.fst) i) ×ˢ (Set.univ : Set K)) → i.fst × K :=
      fun p => (e.symm ⟨p.1.1, p.2.1⟩, p.1.2)
    have heK : Continuous eK :=
      (e.symm.continuous.comp (continuous_fst.comp continuous_subtype_val |>.subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.range (@Sigma.mk I (fun j => j.fst) i) ×ˢ (Set.univ : Set K)).domRestrict
        (fun p : (Σ j : I, j.fst) × K => (ev p.1, p.2)) = g ∘ eK := by
      funext ⟨⟨p, k'⟩, hp, _⟩
      obtain ⟨a', ha'⟩ := hp
      have hpt : ∀ (q : Σ j : I, j.fst) (b : i.fst) (hq' : Sigma.mk i b = q),
          (ev q, k') = (i.2 (e.symm ⟨q, ⟨b, hq'⟩⟩), k') := by
        rintro _ b rfl
        have hinv : e.symm ⟨⟨i, b⟩, ⟨b, rfl⟩⟩ = b := by
          change e.symm (e b) = b; exact e.symm_apply_apply b
        change (i.2 b, k') = (i.2 (e.symm ⟨⟨i, b⟩, ⟨b, rfl⟩⟩), k')
        rw [hinv]
      exact hpt p a' ha'
    rw [hEq]
    exact cont_comp hg heK
  exact (hopen i).continuousOn_iff.mp hsub hmem

private lemma isQuotientMap_kProd_left {X₀ X Z : Type} [tX₀ : TopologicalSpace X₀]
    [CompactlyGeneratedSpace X₀] [tX : TopologicalSpace X] [tZ : TopologicalSpace Z]
    {q : X₀ → X} (hq : IsQuotientMap q) :
    @IsQuotientMap (X₀ × Z) (X × Z)
      (kTop (X₀ × Z) instTopologicalSpaceProd)
      (kTop (X × Z) instTopologicalSpaceProd)
      (Prod.map q id) := by
  let t₀ : TS (X₀ × Z) := ⟨kTop (X₀ × Z) (@instTopologicalSpaceProd X₀ Z tX₀ tZ)⟩
  let t₁ : TS (X × Z) := ⟨kTop (X × Z) (@instTopologicalSpaceProd X Z tX tZ)⟩
  have hcont : @Continuous (X₀ × Z) (X × Z) t₀.t t₁.t (Prod.map q id) :=
    @kTopContinuous (X₀ × Z) (X × Z) (@instTopologicalSpaceProd X₀ Z tX₀ tZ)
      (@instTopologicalSpaceProd X Z tX tZ) (Prod.map q id)
      (hq.continuous.prodMap continuous_id)
  have hco : t₁.t = coinduced (Prod.map q id) t₀.t := le_antisymm
    (by
      rw [← @continuous_id_iff_le (X × Z) t₁.t (coinduced (Prod.map q id) t₀.t)]
      refine @continuous_from_compactlyGenerated.{0} (X × Z) (X × Z)
        (@instTopologicalSpaceProd X Z tX tZ) (coinduced (Prod.map q id) t₀.t) id fun K γ => ?_
      have hα : @Continuous K X inferInstance tX (Prod.fst ∘ γ) :=
        @Continuous.mk K X inferInstance tX (Prod.fst ∘ γ)
          fun s hs => @Continuous.isOpen_preimage K (X × Z) inferInstance
            (@instTopologicalSpaceProd X Z tX tZ) γ.toFun γ.2 _
            (@Continuous.isOpen_preimage (X × Z) X
              (@instTopologicalSpaceProd X Z tX tZ) tX Prod.fst
              (@continuous_fst X Z tX tZ) s hs)
      have hβ : @Continuous K Z inferInstance tZ (Prod.snd ∘ γ) :=
        @Continuous.mk K Z inferInstance tZ (Prod.snd ∘ γ)
          fun s hs => @Continuous.isOpen_preimage K (X × Z) inferInstance
            (@instTopologicalSpaceProd X Z tX tZ) γ.toFun γ.2 _
            (@Continuous.isOpen_preimage (X × Z) Z
              (@instTopologicalSpaceProd X Z tX tZ) tZ Prod.snd
              (@continuous_snd X Z tX tZ) s hs)
      have hlift : @Continuous (X₀ × K) (X × Z) (@instTopologicalSpaceProd X₀ K tX₀ inferInstance)
          (coinduced (Prod.map q id) t₀.t) (fun p => (q p.1, (γ p.2).2)) := by
        have h1 : @Continuous (X₀ × K) (X₀ × K)
            (@instTopologicalSpaceProd X₀ K tX₀ inferInstance)
            (kTop (X₀ × K) (@instTopologicalSpaceProd X₀ K tX₀ inferInstance)) id :=
          continuous_prod_compHaus_to_kTop X₀ K
        have h2 : @Continuous (X₀ × K) (X₀ × Z)
            (kTop (X₀ × K) (@instTopologicalSpaceProd X₀ K tX₀ inferInstance)) t₀.t
            (Prod.map id (Prod.snd ∘ γ)) :=
          @kTopContinuous (X₀ × K) (X₀ × Z)
            (@instTopologicalSpaceProd X₀ K tX₀ inferInstance)
            (@instTopologicalSpaceProd X₀ Z tX₀ tZ) _ (continuous_id.prodMap hβ)
        have h3 : @Continuous (X₀ × Z) (X × Z) t₀.t (coinduced (Prod.map q id) t₀.t)
            (Prod.map q id) :=
          @continuous_coinduced_rng (X₀ × Z) (X × Z) (Prod.map q id) t₀.t
        exact cont_comp h3 (cont_comp h2 h1)
      have hmid : @Continuous (X × K) (X × Z) (@instTopologicalSpaceProd X K tX inferInstance)
          (coinduced (Prod.map q id) t₀.t) (fun p => (p.1, (γ p.2).2)) :=
        @Topology.IsQuotientMap.continuous_lift_prod_left X₀ X K (X × Z)
          tX₀ tX inferInstance (coinduced (Prod.map q id) t₀.t) (compHaus_locallyCompact K) q hq
          (fun p => (p.1, (γ p.2).2)) hlift
      have hpair : @Continuous K (X × K) inferInstance
          (@instTopologicalSpaceProd X K tX inferInstance) (fun k => ((γ k).1, k)) :=
        cont_prodMk hα continuous_id
      exact cont_comp (g := fun p : X × K => (p.1, (γ p.2).2)) (f := fun k => ((γ k).1, k))
        hmid hpair)
    ((@continuous_iff_coinduced_le (X₀ × Z) (X × Z) (Prod.map q id) t₀.t t₁.t).mp hcont)
  exact @Topology.IsQuotientMap.mk (X₀ × Z) (X × Z) t₀.t t₁.t (Prod.map q id)
    (@Topology.IsCoinducing.mk (X₀ × Z) (X × Z) t₀.t t₁.t (Prod.map q id) hco)
    (hq.surjective.prodMap Function.surjective_id)

private lemma isQuotientMap_kProd_right {X₀ X Z : Type} [tX₀ : TopologicalSpace X₀]
    [CompactlyGeneratedSpace X₀] [tX : TopologicalSpace X] [tZ : TopologicalSpace Z]
    {q : X₀ → X} (hq : IsQuotientMap q) :
    @IsQuotientMap (Z × X₀) (Z × X)
      (kTop (Z × X₀) instTopologicalSpaceProd)
      (kTop (Z × X) instTopologicalSpaceProd)
      (Prod.map id q) := by
  let t0 := kTop (Z × X₀) (@instTopologicalSpaceProd Z X₀ tZ tX₀)
  let t1 := kTop (X₀ × Z) (@instTopologicalSpaceProd X₀ Z tX₀ tZ)
  let t2 := kTop (X × Z) (@instTopologicalSpaceProd X Z tX tZ)
  let t3 := kTop (Z × X) (@instTopologicalSpaceProd Z X tZ tX)
  let s₀ : @Homeomorph (Z × X₀) (X₀ × Z) t0 t1 :=
    { toEquiv := Equiv.prodComm Z X₀
      continuous_toFun := @kTopContinuous (Z × X₀) (X₀ × Z) _ _ _ continuous_swap
      continuous_invFun := @kTopContinuous (X₀ × Z) (Z × X₀) _ _ _ continuous_swap }
  let s₁ : @Homeomorph (X × Z) (Z × X) t2 t3 :=
    { toEquiv := Equiv.prodComm X Z
      continuous_toFun := @kTopContinuous (X × Z) (Z × X) _ _ _ continuous_swap
      continuous_invFun := @kTopContinuous (Z × X) (X × Z) _ _ _ continuous_swap }
  have hmid := @isQuotientMap_kProd_left X₀ X Z tX₀ _ tX tZ q hq
  exact (s₁.isQuotientMap.comp hmid).comp s₀.isQuotientMap

private abbrev kPi {ι : Type} (F : ι → Type) (tF : ∀ i, TopologicalSpace (F i)) :
    TopologicalSpace (∀ i, F i) :=
  kTop (∀ i, F i) (@Pi.topologicalSpace ι F tF)

private lemma isQuotientMap_kPi {X₀ X : Type} [tX₀ : TopologicalSpace X₀]
    [CompactlyGeneratedSpace X₀] [tX : TopologicalSpace X]
    {q : X₀ → X} (hq : IsQuotientMap q) :
    ∀ s : ℕ, @IsQuotientMap (Fin s → X₀) (Fin s → X)
      (kPi (fun _ => X₀) (fun _ => tX₀))
      (kPi (fun _ => X) (fun _ => tX))
      (fun f i => q (f i))
  | 0 => by
    let t0 := kPi (fun _ : Fin 0 => X₀) (fun _ => tX₀)
    let t1 := kPi (fun _ : Fin 0 => X) (fun _ => tX)
    let f0 : (Fin 0 → X₀) → (Fin 0 → X) := fun f i => q (f i)
    have hco : t1 = coinduced f0 t0 := le_antisymm
      (by
        rw [← @continuous_id_iff_le (Fin 0 → X) t1 (coinduced f0 t0)]
        haveI : @DiscreteTopology (Fin 0 → X) t1 := @Subsingleton.discreteTopology _ t1 _
        exact @Continuous.mk (Fin 0 → X) (Fin 0 → X) t1 (coinduced f0 t0) id
          fun s _ => @isOpen_discrete (Fin 0 → X) t1 _ s)
      ((@continuous_iff_coinduced_le (Fin 0 → X₀) (Fin 0 → X) f0 t0 t1).mp
        (@kTopContinuous (Fin 0 → X₀) (Fin 0 → X)
          (@Pi.topologicalSpace _ _ fun _ => tX₀) (@Pi.topologicalSpace _ _ fun _ => tX) f0
          ((@continuous_pi_iff (Fin 0 → X₀) (Fin 0) (fun _ => X)
            (@Pi.topologicalSpace _ _ fun _ => tX₀) (fun _ => tX) f0).mpr
            fun i => Fin.elim0 i)))
    exact ⟨⟨hco⟩, fun _ => ⟨Fin.elim0, funext fun i => Fin.elim0 i⟩⟩
  | s + 1 => by
    let tPi0 : TS (Fin s → X₀) := ⟨kPi (fun _ : Fin s => X₀) (fun _ => tX₀)⟩
    let tPi1 : TS (Fin s → X) := ⟨kPi (fun _ : Fin s => X) (fun _ => tX)⟩
    let tS0 : TS (Fin (s + 1) → X₀) := ⟨kPi (fun _ : Fin (s + 1) => X₀) (fun _ => tX₀)⟩
    let tS1 : TS (Fin (s + 1) → X) := ⟨kPi (fun _ : Fin (s + 1) => X) (fun _ => tX)⟩
    let tP0 : TS (X₀ × (Fin s → X₀)) :=
      ⟨kTop (X₀ × (Fin s → X₀)) (@instTopologicalSpaceProd _ _ tX₀ tPi0.t)⟩
    let tP1 : TS (X × (Fin s → X₀)) :=
      ⟨kTop (X × (Fin s → X₀)) (@instTopologicalSpaceProd _ _ tX tPi0.t)⟩
    let tP2 : TS (X × (Fin s → X)) :=
      ⟨kTop (X × (Fin s → X)) (@instTopologicalSpaceProd _ _ tX tPi1.t)⟩
    have hcons : ∀ {Y : Type} (tY : TopologicalSpace Y) (K : CompHaus.{0})
        (f0 : K → Y) (ft : K → Fin s → Y),
        @Continuous K Y inferInstance tY f0 →
        @Continuous K (Fin s → Y) inferInstance
          (@Pi.topologicalSpace (Fin s) (fun _ => Y) (fun _ => tY)) ft →
        @Continuous K (Fin (s + 1) → Y) inferInstance
          (@Pi.topologicalSpace (Fin (s + 1)) (fun _ => Y) (fun _ => tY))
          (fun k => Fin.cons (f0 k) (ft k)) := fun {Y} tY K f0 ft hf0 hft =>
      (@continuous_pi_iff K (Fin (s + 1)) (fun _ => _) inferInstance (fun _ => tY) _).mpr fun i =>
        match i with
        | ⟨0, _⟩ => hf0
        | ⟨j + 1, hj⟩ =>
          have hj' : j < s := Nat.lt_of_succ_lt_succ hj
          have h := cont_comp (@continuous_apply (Fin s) (fun _ => Y) (fun _ => tY) ⟨j, hj'⟩) hft
          h
    have he₀ : @IsQuotientMap (Fin (s + 1) → X₀) (X₀ × (Fin s → X₀)) tS0.t tP0.t
        (Fin.consEquiv (fun _ => X₀)).symm :=
      homeo_isQuot (Fin.consEquiv (fun _ => X₀)).symm
        (@continuous_from_compactlyGenerated.{0} (Fin (s + 1) → X₀) (X₀ × (Fin s → X₀))
          (@Pi.topologicalSpace (Fin (s + 1)) (fun _ => X₀) (fun _ => tX₀)) tP0.t _ fun K γ =>
          have h0 : @Continuous K X₀ inferInstance tX₀ (fun k => γ k 0) :=
            cont_comp (@continuous_apply (Fin (s + 1)) (fun _ => X₀) (fun _ => tX₀) 0) γ.2
          have ht0 : @Continuous K (Fin s → X₀) inferInstance
              (@Pi.topologicalSpace _ _ fun _ => tX₀) (fun k i => γ k i.succ) :=
            (@continuous_pi_iff K (Fin s) (fun _ => X₀) inferInstance (fun _ => tX₀)
              (fun k i => γ k i.succ)).mpr fun i =>
              cont_comp (@continuous_apply (Fin (s + 1)) (fun _ => X₀) (fun _ => tX₀) i.succ) γ.2
          have ht : @Continuous K (Fin s → X₀) inferInstance tPi0.t (fun k i => γ k i.succ) :=
            (@continuous_from_compHaus_kTop_iff K (Fin s → X₀) inferInstance _ _
              (@Pi.topologicalSpace _ _ fun _ => tX₀) (fun k i => γ k i.succ)).mpr ht0
          (@continuous_from_compHaus_kTop_iff K (X₀ × (Fin s → X₀)) inferInstance _ _
            (@instTopologicalSpaceProd X₀ (Fin s → X₀) tX₀ tPi0.t) _).mpr (cont_prodMk h0 ht))
        (@continuous_from_compactlyGenerated.{0} (X₀ × (Fin s → X₀)) (Fin (s + 1) → X₀)
          (@instTopologicalSpaceProd X₀ (Fin s → X₀) tX₀ tPi0.t) tS0.t _ fun K γ =>
          have h0 : @Continuous K X₀ inferInstance tX₀ (fun k => (γ k).1) :=
            cont_comp (tY := @instTopologicalSpaceProd X₀ (Fin s → X₀) tX₀ tPi0.t)
              (@continuous_fst X₀ (Fin s → X₀) tX₀ tPi0.t) (cmap_cont γ)
          have ht : @Continuous K (Fin s → X₀) inferInstance
              (@Pi.topologicalSpace _ _ fun _ => tX₀) (fun k => (γ k).2) :=
            cont_le_rng (kTop_le (Fin s → X₀) _)
              (cont_comp (tY := @instTopologicalSpaceProd X₀ (Fin s → X₀) tX₀ tPi0.t)
                (@continuous_snd X₀ (Fin s → X₀) tX₀ tPi0.t) (cmap_cont γ))
          (@continuous_from_compHaus_kTop_iff K (Fin (s + 1) → X₀) inferInstance _ _
            (@Pi.topologicalSpace (Fin (s + 1)) (fun _ => X₀) (fun _ => tX₀)) _).mpr
            (hcons tX₀ K _ _ h0 ht))
    have he₁ : @IsQuotientMap (X × (Fin s → X)) (Fin (s + 1) → X) tP2.t tS1.t
        (Fin.consEquiv (fun _ => X)) :=
      homeo_isQuot (Fin.consEquiv (fun _ => X))
        (@continuous_from_compactlyGenerated.{0} (X × (Fin s → X)) (Fin (s + 1) → X)
          (@instTopologicalSpaceProd X (Fin s → X) tX tPi1.t) tS1.t _ fun K γ =>
          have h0 : @Continuous K X inferInstance tX (fun k => (γ k).1) :=
            cont_comp (tY := @instTopologicalSpaceProd X (Fin s → X) tX tPi1.t)
              (@continuous_fst X (Fin s → X) tX tPi1.t) (cmap_cont γ)
          have ht : @Continuous K (Fin s → X) inferInstance
              (@Pi.topologicalSpace _ _ fun _ => tX) (fun k => (γ k).2) :=
            cont_le_rng (kTop_le (Fin s → X) _)
              (cont_comp (tY := @instTopologicalSpaceProd X (Fin s → X) tX tPi1.t)
                (@continuous_snd X (Fin s → X) tX tPi1.t) (cmap_cont γ))
          (@continuous_from_compHaus_kTop_iff K (Fin (s + 1) → X) inferInstance _ _
            (@Pi.topologicalSpace (Fin (s + 1)) (fun _ => X) (fun _ => tX)) _).mpr
            (hcons tX K _ _ h0 ht))
        (@continuous_from_compactlyGenerated.{0} (Fin (s + 1) → X) (X × (Fin s → X))
          (@Pi.topologicalSpace (Fin (s + 1)) (fun _ => X) (fun _ => tX)) tP2.t _ fun K γ =>
          have h0 : @Continuous K X inferInstance tX (fun k => γ k 0) :=
            cont_comp (@continuous_apply (Fin (s + 1)) (fun _ => X) (fun _ => tX) 0) γ.2
          have ht0 : @Continuous K (Fin s → X) inferInstance
              (@Pi.topologicalSpace _ _ fun _ => tX) (fun k i => γ k i.succ) :=
            (@continuous_pi_iff K (Fin s) (fun _ => X) inferInstance (fun _ => tX)
              (fun k i => γ k i.succ)).mpr fun i =>
              cont_comp (@continuous_apply (Fin (s + 1)) (fun _ => X) (fun _ => tX) i.succ) γ.2
          have ht : @Continuous K (Fin s → X) inferInstance tPi1.t (fun k i => γ k i.succ) :=
            (@continuous_from_compHaus_kTop_iff K (Fin s → X) inferInstance _ _
              (@Pi.topologicalSpace _ _ fun _ => tX) (fun k i => γ k i.succ)).mpr ht0
          (@continuous_from_compHaus_kTop_iff K (X × (Fin s → X)) inferInstance _ _
            (@instTopologicalSpaceProd X (Fin s → X) tX tPi1.t) _).mpr (cont_prodMk h0 ht))
    have ih := isQuotientMap_kPi hq s
    haveI : @CompactlyGeneratedSpace (Fin s → X₀) tPi0.t := kTop_cg _ _
    have hleft := @isQuotientMap_kProd_left X₀ X (Fin s → X₀) tX₀ _ tX tPi0.t q hq
    have hright := @isQuotientMap_kProd_right (Fin s → X₀) (Fin s → X) X
      tPi0.t _ tPi1.t tX (fun f i => q (f i)) ih
    have hcomp := isQuot_comp (isQuot_comp he₁ (isQuot_comp hright hleft)) he₀
    have hfun : (Fin.consEquiv (fun _ => X) ∘ Prod.map id (fun f i => q (f i)) ∘
        Prod.map q id ∘ (Fin.consEquiv (fun _ => X₀)).symm) =
        fun (f : Fin (s + 1) → X₀) i => q (f i) := by
      funext f i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [← hfun]
    exact hcomp

private lemma continuous_kProd_sigma_inv {ι Z : Type} {A : ι → Type}
    [tA : ∀ i, TopologicalSpace (A i)] [tZ : TopologicalSpace Z] :
    @Continuous ((Σ i, A i) × Z) (Σ i, A i × Z)
      (kTop ((Σ i, A i) × Z) instTopologicalSpaceProd)
      (@instTopologicalSpaceSigma ι _ (fun i => kTop (A i × Z) instTopologicalSpaceProd))
      (fun p => ⟨p.1.1, (p.1.2, p.2)⟩) := by
  classical
  let tSig : TopologicalSpace (Σ i, A i × Z) :=
    @instTopologicalSpaceSigma ι _ (fun i => kTop (A i × Z) instTopologicalSpaceProd)
  refine @continuous_from_compactlyGenerated.{0} ((Σ i, A i) × Z) (Σ i, A i × Z)
    instTopologicalSpaceProd tSig _ fun K γ => ?_
  rw [continuous_iff_continuousAt]
  intro k₀
  let i₀ := (γ k₀).1.1
  let U : Set K := (fun k => (γ k).1.1) ⁻¹' {i₀}
  have hidx : @Continuous K ι _ ⊥ (fun k : K => (γ k).1.1) := by
    letI : TopologicalSpace ι := ⊥
    have hfst : Continuous (Sigma.fst : (Σ i, A i) → ι) :=
      continuous_sigma_iff.mpr fun _ => continuous_const
    exact hfst.comp (continuous_fst.comp γ.2)
  have hopen : IsOpen U :=
    @Continuous.isOpen_preimage K ι _ ⊥ _ hidx {i₀} trivial
  have hclosed : IsClosed U := by
    letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    exact (isClosed_discrete {i₀}).preimage hidx
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hclosed.isCompact
  let gU : U → A i₀ × Z := fun u => (cast (congrArg A u.2) (γ u.1).1.2, (γ u.1).2)
  have hgU_fst : Continuous (fun u : U => (gU u).1) := by
    rw [continuous_def]
    intro s hs
    have hsig : IsOpen (Sigma.mk i₀ '' s : Set (Σ i, A i)) := by
      rw [isOpen_sigma_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi
        convert hs using 1
        ext x
        simp
      · convert isOpen_empty using 1
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        rintro y _ hy
        exact hi (congrArg Sigma.fst hy).symm
    have hpre : (fun u : U => (gU u).1) ⁻¹' s =
        Subtype.val ⁻¹' ((Prod.fst ∘ γ) ⁻¹' (Sigma.mk i₀ '' s)) := by
      ext ⟨u, hu⟩
      simp only [Set.mem_preimage, Set.mem_image, gU, Function.comp_apply]
      have hu' : (γ u).1.1 = i₀ := hu
      constructor
      · intro h
        refine ⟨cast (congrArg A hu') (γ u).1.2, h, Sigma.ext hu'.symm ?_⟩
        have hcc : ∀ (j₁ j₂ : ι) (hj : j₁ = j₂) (x : A j₁),
            HEq (cast (congrArg A hj) x) x := by rintro j _ rfl x; rfl
        exact hcc _ _ hu' (γ u).1.2
      · rintro ⟨a, ha, heq⟩
        have h1 : a = cast (congrArg A hu') (γ u).1.2 := by
          have h2 : HEq a (γ u).1.2 := (Sigma.mk.inj_iff.mp heq).2
          have hcc : ∀ (j₁ j₂ : ι) (hj : j₁ = j₂) (x : A j₁),
              HEq (cast (congrArg A hj) x) x := by rintro j _ rfl x; rfl
          exact eq_of_heq (h2.trans (hcc _ _ hu' (γ u).1.2).symm)
        rwa [← h1]
    rw [hpre]
    exact (hsig.preimage (continuous_fst.comp γ.2)).preimage continuous_subtype_val
  have hgU : @Continuous U (A i₀ × Z) inferInstance
      (kTop (A i₀ × Z) (@instTopologicalSpaceProd _ _ (tA i₀) tZ)) gU :=
    (@continuous_from_compHaus_kTop_iff U (A i₀ × Z) _ _ _
      (@instTopologicalSpaceProd _ _ (tA i₀) tZ) _).mpr
      (cont_prodMk hgU_fst (cont_comp (g := Prod.snd ∘ γ) (f := Subtype.val)
        (cont_comp (g := Prod.snd) (f := γ.toFun)
          (@continuous_snd (Σ i, A i) Z (@instTopologicalSpaceSigma _ _ tA) tZ) γ.2)
        continuous_subtype_val))
  letI : TopologicalSpace (Σ i, A i × Z) := tSig
  have hcomp : Continuous (fun u : U => (⟨i₀, gU u⟩ : Σ i, A i × Z)) :=
    cont_comp (@continuous_sigmaMk ι (fun i => A i × Z)
      (fun i => kTop (A i × Z) (@instTopologicalSpaceProd _ _ (tA i) tZ)) i₀) hgU
  let F : K → Σ i, A i × Z := fun k =>
    if hk : k ∈ U then ⟨i₀, gU ⟨k, hk⟩⟩ else ⟨i₀, gU ⟨k₀, rfl⟩⟩
  have hFon : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict F = fun u : U => (⟨i₀, gU u⟩ : Σ i, A i × Z) := by
      funext ⟨k, hk⟩; simp [Set.domRestrict, F, hk]
    rw [hEq]
    exact hcomp
  have heq : Set.EqOn (fun k => (⟨(γ k).1.1, ((γ k).1.2, (γ k).2)⟩ : Σ i, A i × Z)) F U := by
    intro k hk
    change (⟨(γ k).1.1, ((γ k).1.2, (γ k).2)⟩ : Σ i, A i × Z) =
      if hk' : k ∈ U then ⟨i₀, gU ⟨k, hk'⟩⟩ else _
    rw [dif_pos hk]
    dsimp only [gU]
    have hk' : (γ k).1.1 = i₀ := hk
    refine Sigma.ext hk' ?_
    have : ∀ (j₁ j₂ : ι) (hj : j₁ = j₂) (a : A j₁) (z : Z),
        HEq (a, z) (cast (congrArg A hj) a, z) := by
      rintro j _ rfl a z; rfl
    exact this (γ k).1.1 i₀ hk' (γ k).1.2 (γ k).2
  exact ((hopen.continuousOn_iff.mp hFon) rfl).congr
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds rfl) fun k hk => (heq hk).symm)

private lemma continuous_kPi_sigma_inv (s : ℕ) {ι : Type} {A : ι → Type}
    [tA : ∀ i, TopologicalSpace (A i)] :
    @Continuous (Fin s → Σ i, A i) (Σ r : Fin s → ι, ∀ j : Fin s, A (r j))
      (kPi (fun _ => Σ i, A i) (fun _ => inferInstance))
      (@instTopologicalSpaceSigma (Fin s → ι) _ (fun r => kPi (fun j => A (r j)) (fun j => tA _)))
      (fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩) := by
  classical
  let tSig : TopologicalSpace (Σ r : Fin s → ι, ∀ j : Fin s, A (r j)) :=
    @instTopologicalSpaceSigma (Fin s → ι) _ (fun r => kPi (fun j => A (r j)) (fun j => tA _))
  refine @continuous_from_compactlyGenerated.{0} _ _ inferInstance tSig _ fun K γ => ?_
  rw [continuous_iff_continuousAt]
  intro k₀
  let r₀ : Fin s → ι := fun j => (γ k₀ j).1
  let U : Set K := ⋂ j : Fin s, (fun k => (γ k j).1) ⁻¹' {r₀ j}
  have hidx : ∀ j : Fin s, @Continuous K ι _ ⊥ (fun k : K => (γ k j).1) := fun j => by
    letI : TopologicalSpace ι := ⊥
    have hfst : Continuous (Sigma.fst : (Σ i, A i) → ι) :=
      continuous_sigma_iff.mpr fun _ => continuous_const
    exact hfst.comp ((continuous_apply j).comp γ.2)
  have hopen : IsOpen U := isOpen_iInter_of_finite fun j =>
    @Continuous.isOpen_preimage K ι _ ⊥ _ (hidx j) {r₀ j} trivial
  have hclosed : IsClosed U := isClosed_iInter fun j => by
    letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    exact (isClosed_discrete {r₀ j}).preimage (hidx j)
  have hk₀ : k₀ ∈ U := Set.mem_iInter.mpr fun _ => rfl
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hclosed.isCompact
  have huEq : ∀ (u : U) (j : Fin s), (γ u.1 j).1 = r₀ j := fun u j => Set.mem_iInter.mp u.2 j
  let gU : U → ∀ j : Fin s, A (r₀ j) := fun u j => cast (congrArg A (huEq u j)) (γ u.1 j).2
  have hgU : @Continuous U (∀ j : Fin s, A (r₀ j)) inferInstance
      (kPi (fun j => A (r₀ j)) (fun j => tA (r₀ j))) gU := by
    rw [@continuous_from_compHaus_kTop_iff U (∀ j : Fin s, A (r₀ j)) _ _ _
      (@Pi.topologicalSpace _ _ (fun j => tA (r₀ j))) _]
    refine (@continuous_pi_iff U (Fin s) (fun j => A (r₀ j)) inferInstance
      (fun j => tA (r₀ j)) gU).mpr fun j => ?_
    rw [continuous_def]
    intro V hV
    have hsig : IsOpen (Sigma.mk (r₀ j) '' V : Set (Σ i, A i)) := by
      rw [isOpen_sigma_iff]
      intro i
      by_cases hi : i = r₀ j
      · subst hi
        convert hV using 1
        ext x; simp
      · convert isOpen_empty using 1
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        rintro y _ hy
        exact hi (congrArg Sigma.fst hy).symm
    have hpre : (fun u : U => gU u j) ⁻¹' V =
        Subtype.val ⁻¹' ((fun k => γ k j) ⁻¹' (Sigma.mk (r₀ j) '' V)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image, gU]
      have hj := huEq u j
      constructor
      · intro h
        refine ⟨cast (congrArg A hj) (γ u.1 j).2, h, Sigma.ext hj.symm ?_⟩
        have hcc : ∀ (j₁ j₂ : ι) (hje : j₁ = j₂) (x : A j₁),
            HEq (cast (congrArg A hje) x) x := by rintro j' _ rfl x; rfl
        exact hcc _ _ hj (γ u.1 j).2
      · rintro ⟨a, ha, heq⟩
        have h1 : a = cast (congrArg A hj) (γ u.1 j).2 := by
          have h2 : HEq a (γ u.1 j).2 := (Sigma.mk.inj_iff.mp heq).2
          have hcc : ∀ (j₁ j₂ : ι) (hje : j₁ = j₂) (x : A j₁),
              HEq (cast (congrArg A hje) x) x := by rintro j' _ rfl x; rfl
          exact eq_of_heq (h2.trans (hcc _ _ hj (γ u.1 j).2).symm)
        rwa [← h1]
    rw [hpre]
    exact (hsig.preimage ((@continuous_apply (Fin s) (fun _ => Σ i, A i) _ j).comp γ.2)).preimage
      continuous_subtype_val
  letI : TopologicalSpace (Σ r : Fin s → ι, ∀ j : Fin s, A (r j)) := tSig
  have hcomp : Continuous (fun u : U => (⟨r₀, gU u⟩ : Σ r : Fin s → ι, ∀ j : Fin s, A (r j))) :=
    cont_comp (@continuous_sigmaMk (Fin s → ι) (fun r => ∀ j : Fin s, A (r j))
      (fun r => kPi (fun j => A (r j)) (fun j => tA (r j))) r₀) hgU
  let F : K → Σ r : Fin s → ι, ∀ j : Fin s, A (r j) := fun k =>
    if hk : k ∈ U then ⟨r₀, gU ⟨k, hk⟩⟩ else ⟨r₀, gU ⟨k₀, hk₀⟩⟩
  have hFon : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict F = fun u : U =>
        (⟨r₀, gU u⟩ : Σ r : Fin s → ι, ∀ j : Fin s, A (r j)) := by
      funext ⟨k, hk⟩; simp [Set.domRestrict, F, hk]
    rw [hEq]
    exact hcomp
  have heq : Set.EqOn (fun k => (⟨fun j => (γ k j).1, fun j => (γ k j).2⟩ :
        Σ r : Fin s → ι, ∀ j : Fin s, A (r j))) F U := by
    intro k hk
    change (⟨fun j => (γ k j).1, fun j => (γ k j).2⟩ :
        Σ r : Fin s → ι, ∀ j : Fin s, A (r j)) =
      if hk' : k ∈ U then ⟨r₀, gU ⟨k, hk'⟩⟩ else _
    rw [dif_pos hk]
    dsimp only [gU]
    have hr : (fun j => (γ k j).1) = r₀ := funext fun j => Set.mem_iInter.mp hk j
    refine Sigma.ext hr ?_
    refine Function.hfunext rfl fun j₁ j₂ hj => ?_
    cases hj
    have hj' : (γ k j₁).1 = r₀ j₁ := Set.mem_iInter.mp hk j₁
    have : ∀ (a b : ι) (hab : a = b) (x : A a), HEq x (cast (congrArg A hab) x) := by
      rintro a _ rfl x; rfl
    exact this (γ k j₁).1 (r₀ j₁) hj' (γ k j₁).2
  exact ((hopen.continuousOn_iff.mp hFon) hk₀).congr
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds hk₀) fun k hk => (heq hk).symm)

private lemma isQuotientMap_sigmaMap {ι : Type} {A B : ι → Type}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
    (f : ∀ i, A i → B i) (hf : ∀ i, IsQuotientMap (f i)) :
    IsQuotientMap (Sigma.map id f) := by
  refine ⟨⟨?_⟩,
    fun ⟨i, b⟩ => let ⟨a, ha⟩ := (hf i).surjective b; ⟨⟨i, a⟩, Sigma.ext rfl (heq_of_eq ha)⟩⟩
  ext s
  rw [isOpen_coinduced, isOpen_sigma_iff, isOpen_sigma_iff]
  exact forall_congr' fun i => (hf i).isOpen_preimage.symm

/-! ### Part 2: Basic prolongation identities and flat quotient presentation -/

private lemma prolong_ind {T : GammaSpace} {X : PointedTop}
    (motive : prolong T X → Prop)
    (h : ∀ (r : ℕ) (a : T.obj r) (x : Fin r → X), motive (prolongMk T X r a x))
    (z : prolong T X) : motive z :=
  @Quot.ind _ (ProlongStep T X) motive
    (@Quot.ind _ (WedgeRel (fun n => smash (T.obj n) (powSpace X n)))
      (fun u => motive (Quot.mk (ProlongStep T X) u))
      (fun p => @Quot.ind _ (SmashRel (T.obj p.1) (powSpace X p.1))
        (fun s => motive (Quot.mk (ProlongStep T X)
          (wedgeMk (fun n => smash (T.obj n) (powSpace X n)) p.1 s)))
        (fun pair => h p.1 pair.1 pair.2) p.2)) z

private abbrev RawTriple (T : GammaSpace) (X : PointedTop) : Type :=
  Σ r : ℕ, (T.obj r) × (Fin r → X)

private abbrev rawTripleTop (T : GammaSpace) (X : PointedTop) : TopologicalSpace (RawTriple T X) :=
  @instTopologicalSpaceSigma ℕ (fun r => (T.obj r) × (Fin r → X))
    (fun r => (kProd (T.obj r) (powSpace X r)).top)

private lemma rawTriple_cg (T : GammaSpace) (X : PointedTop) :
    @CompactlyGeneratedSpace (RawTriple T X) (rawTripleTop T X) :=
  @UCompactlyGeneratedSpace.mk (RawTriple T X) (rawTripleTop T X) <| by
    letI : ∀ r, TopologicalSpace ((T.obj r) × (Fin r → X)) :=
      fun r => (kProd (T.obj r) (powSpace X r)).top
    haveI : ∀ r, CompactlyGeneratedSpace ((T.obj r) × (Fin r → X)) :=
      fun r => (kProd (T.obj r) (powSpace X r)).cg
    exact UCompactlyGeneratedSpace.le_compactlyGenerated

private def rawMk (T : GammaSpace) (X : PointedTop) (p : RawTriple T X) : prolong T X :=
  prolongMk T X p.1 p.2.1 p.2.2

private lemma rawMk_surjective (T : GammaSpace) (X : PointedTop) :
    Function.Surjective (rawMk T X) :=
  fun z => prolong_ind (fun w => ∃ p, rawMk T X p = w) (fun r a x => ⟨⟨r, (a, x)⟩, rfl⟩) z

private lemma isQuotientMap_rawMk (T : GammaSpace) (X : PointedTop) :
    @IsQuotientMap (RawTriple T X) (prolong T X) (rawTripleTop T X) (prolong T X).top
      (rawMk T X) := by
  letI : ∀ r, TopologicalSpace ((T.obj r) × (Fin r → X)) :=
    fun r => (kProd (T.obj r) (powSpace X r)).top
  have h1 := @isQuotientMap_sigmaMap ℕ
    (fun r => (T.obj r) × (Fin r → X))
    (fun r => smash (T.obj r) (powSpace X r))
    (fun r => (kProd (T.obj r) (powSpace X r)).top)
    (fun r => (smash (T.obj r) (powSpace X r)).top)
    (fun r => Quot.mk (SmashRel (T.obj r) (powSpace X r)))
    (fun r => @isQuotientMap_quot_mk _ (kProd (T.obj r) (powSpace X r)).top _)
  have h2 : IsQuotientMap (Quot.mk (WedgeRel (fun r => smash (T.obj r) (powSpace X r)))) :=
    isQuotientMap_quot_mk
  have h3 : IsQuotientMap (Quot.mk (ProlongStep T X)) := isQuotientMap_quot_mk
  exact h3.comp (h2.comp h1)

private lemma prolongMk_pt_left (T : GammaSpace) (X : PointedTop) (r : ℕ) (x : Fin r → X) :
    prolongMk T X r (T.obj r).pt x = (prolong T X).pt :=
  congrArg (Quot.mk (ProlongStep T X))
    (Quot.sound (Or.inr ⟨Quot.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩),
      congrArg (smashMk (T.obj 0) (powSpace X 0) (T.obj 0).pt)
        (funext fun i => Fin.elim0 i)⟩))

private lemma prolongMk_pt_right (T : GammaSpace) (X : PointedTop) (r : ℕ) (a : T.obj r) :
    prolongMk T X r a (fun _ => X.pt) = (prolong T X).pt :=
  congrArg (Quot.mk (ProlongStep T X))
    (Quot.sound (Or.inr ⟨Quot.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩),
      congrArg (smashMk (T.obj 0) (powSpace X 0) (T.obj 0).pt)
        (funext fun i => Fin.elim0 i)⟩))

private lemma prolongMk_map (T : GammaSpace) (X : PointedTop) {r s : ℕ} (f : GammaHom r s)
    (a : T.obj r) (x : Fin s → X) :
    prolongMk T X s ((T.map f).toFun a) x = prolongMk T X r a (powPullback X f x) :=
  Quot.sound ⟨r, s, f, a, x, rfl, rfl⟩

private lemma prolongMk_eq_pt_of_base (T : GammaSpace) (X : PointedTop) (r : ℕ)
    (p : (T.obj r) × (Fin r → X)) (hp : IsBasePair (T.obj r) (powSpace X r) p) :
    prolongMk T X r p.1 p.2 = (prolong T X).pt := by
  rcases hp with h1 | h2
  · rw [h1]; exact prolongMk_pt_left T X r p.2
  · rw [h2]; exact prolongMk_pt_right T X r p.1

private lemma map_const_none (S : GammaSpace) {r s : ℕ} (a : S.obj r) :
    (S.map ⟨fun _ => none, rfl⟩).toFun a = (S.obj s).pt := by
  let f₁ : GammaHom r 0 := ⟨fun _ => none, rfl⟩
  let f₂ : GammaHom 0 s := ⟨fun _ => none, rfl⟩
  have hcomp : f₂.comp f₁ = ⟨fun _ => none, rfl⟩ := rfl
  rw [← hcomp, S.map_comp]
  have h0 : (S.map f₁).toFun a = (S.obj 0).pt := @Subsingleton.elim _ S.reduced _ _
  rw [h0]
  exact (S.map f₂).map_pt

private lemma powPullback_comp (X : PointedTop) {r s t : ℕ} (g : GammaHom s t) (f : GammaHom r s)
    (x : Fin t → X) :
    powPullback X (g.comp f) x = powPullback X f (powPullback X g x) := by
  funext i
  simp only [powPullback, GammaHom.comp, Function.comp_apply]
  cases f.toFun (some i) with
  | none => simp [g.map_none]
  | some j => rfl

private lemma prolongMapFun_mk (T : GammaSpace) {X Y : PointedTop} (h : X → Y) (hpt : h X.pt = Y.pt)
    (r : ℕ) (a : T.obj r) (x : Fin r → X) :
    prolongMapFun T h hpt (prolongMk T X r a x) = prolongMk T Y r a (fun i => h (x i)) :=
  rfl

/-! ### Part 3: Finite disjoint-union reindexing morphisms in `Γᵒᵖ` -/

private noncomputable def blockLen {s : ℕ} (r : Fin s → ℕ) : ℕ :=
  Fintype.card (Σ i : Fin s, Fin (r i))

private noncomputable def blockEquiv {s : ℕ} (r : Fin s → ℕ) :
    (Σ i : Fin s, Fin (r i)) ≃ Fin (blockLen r) :=
  Fintype.equivFin (Σ i : Fin s, Fin (r i))

private noncomputable def blockIn {s : ℕ} (r : Fin s → ℕ) (i : Fin s) :
    GammaHom (r i) (blockLen r) where
  toFun o := o.map fun a => blockEquiv r ⟨i, a⟩
  map_none := rfl

private noncomputable def blockPaste {s : ℕ} {X : PointedTop} (r : Fin s → ℕ)
    (x : ∀ i : Fin s, Fin (r i) → X) : Fin (blockLen r) → X :=
  fun m => x ((blockEquiv r).symm m).1 ((blockEquiv r).symm m).2

private lemma gammaHom_ext {r s : ℕ} {f g : GammaHom r s}
    (h : ∀ o : Option (Fin r), f.toFun o = g.toFun o) : f = g := by
  cases f; cases g; congr 1; exact funext h

private def castGammaHom {a b : ℕ} (h : a = b) : GammaHom a b :=
  ⟨fun o => o.map (cast (congrArg Fin h)), rfl⟩

private lemma map_castGammaHom (S : GammaSpace) {a b : ℕ} (h : a = b) (u : S.obj a) :
    (S.map (castGammaHom h)).toFun u = cast (congrArg (fun n => (S.obj n : Type)) h) u := by
  subst h
  have hid : castGammaHom (rfl : a = a) = GammaHom.id a := by
    apply gammaHom_ext; intro o; cases o <;> rfl
  rw [hid]
  exact S.map_id a u

private lemma powPullback_blockIn {s : ℕ} {X : PointedTop} (r : Fin s → ℕ)
    (x : ∀ i : Fin s, Fin (r i) → X) (i : Fin s) :
    powPullback X (blockIn r i) (blockPaste r x) = x i := by
  funext a
  simp only [powPullback, blockIn, blockPaste, Option.map_some]
  exact congrArg (fun p : Σ j : Fin s, Fin (r j) => x p.1 p.2)
    (Equiv.symm_apply_apply (blockEquiv r) ⟨i, a⟩)

private noncomputable def blockDrop {s : ℕ} (r : Fin s → ℕ) (k : Fin s) :
    GammaHom (blockLen r) (blockLen (Function.update r k 0)) where
  toFun o := o.bind fun m =>
    let p := (blockEquiv r).symm m
    if h : p.1 = k then none
    else some (blockEquiv (Function.update r k 0)
      ⟨p.1, cast (congrArg Fin (Function.update_of_ne h 0 r).symm) p.2⟩)
  map_none := rfl

private noncomputable def blockCongr {s : ℕ} (r : Fin s → ℕ) (k : Fin s) (r' : ℕ)
    (f : GammaHom (r k) r') :
    GammaHom (blockLen r) (blockLen (Function.update r k r')) where
  toFun o := o.bind fun m =>
    let p := (blockEquiv r).symm m
    if h : p.1 = k then
      (f.toFun (some (cast (congrArg (fun j => Fin (r j)) h) p.2))).map fun b =>
        blockEquiv (Function.update r k r')
          ⟨k, cast (congrArg Fin (Function.update_self k r' r).symm) b⟩
    else
      some (blockEquiv (Function.update r k r')
        ⟨p.1, cast (congrArg Fin (Function.update_of_ne h r' r).symm) p.2⟩)
  map_none := rfl

private def reindexLen {s₁ s₂ : ℕ} (g : GammaHom s₁ s₂) (r : Fin s₂ → ℕ) : Fin s₁ → ℕ :=
  fun i =>
    match g.toFun (some i) with
    | none => 0
    | some j => r j

private lemma reindexLen_some {s₁ s₂ : ℕ} (g : GammaHom s₁ s₂) (r : Fin s₂ → ℕ)
    (i : Fin s₁) (j : Fin s₂) (h : g.toFun (some i) = some j) : reindexLen g r i = r j := by
  simp [reindexLen, h]

private noncomputable def blockReindex {s₁ s₂ : ℕ} (g : GammaHom s₁ s₂) (r : Fin s₂ → ℕ) :
    GammaHom (blockLen (reindexLen g r)) (blockLen r) where
  toFun o := o.bind fun m =>
    let p := (blockEquiv (reindexLen g r)).symm m
    match h : g.toFun (some p.1) with
    | none => none
    | some j =>
      some (blockEquiv r ⟨j, cast (congrArg Fin (reindexLen_some g r p.1 j h)) p.2⟩)
  map_none := rfl

private noncomputable def blockFold (s r : ℕ) :
    GammaHom (blockLen (fun _ : Fin s => r)) r where
  toFun o := o.map fun m => ((blockEquiv (fun _ : Fin s => r)).symm m).2
  map_none := rfl

/-! ### Part 4: Forward map `R̂(X) → T̂(Ŝ(X))` -/

private def fwdInner (S T : GammaSpace) (X : PointedTop) (r : ℕ) (x : Fin r → X) :
    prolong T (S.obj r) → prolong T (prolong S X) :=
  prolongMapFun T (fun a => prolongMk S X r a x) (prolongMk_pt_left S X r x)

private lemma fwdInner_pt (S T : GammaSpace) (X : PointedTop) (r : ℕ) (x : Fin r → X) :
    fwdInner S T X r x (prolong T (S.obj r)).pt = (prolong T (prolong S X)).pt :=
  prolongMapPt T (fun a => prolongMk S X r a x) (prolongMk_pt_left S X r x)

private lemma fwdInner_pt_right (S T : GammaSpace) (X : PointedTop) (r : ℕ)
    (w : prolong T (S.obj r)) :
    fwdInner S T X r (fun _ => X.pt) w = (prolong T (prolong S X)).pt := by
  refine prolong_ind (fun w => fwdInner S T X r (fun _ => X.pt) w = (prolong T (prolong S X)).pt)
    (fun s t u => ?_) w
  change prolongMk T (prolong S X) s t (fun i => prolongMk S X r (u i) (fun _ => X.pt)) = _
  have hu : (fun i => prolongMk S X r (u i) (fun _ => X.pt)) = fun _ => (prolong S X).pt :=
    funext fun i => prolongMk_pt_right S X r (u i)
  rw [hu]
  exact prolongMk_pt_right T (prolong S X) s t

private lemma fwdInner_map (S T : GammaSpace) (X : PointedTop) {r₁ r₂ : ℕ} (f : GammaHom r₁ r₂)
    (w : prolong T (S.obj r₁)) (x : Fin r₂ → X) :
    fwdInner S T X r₂ x ((prolongGamma T S).map f |>.toFun w) =
      fwdInner S T X r₁ (powPullback X f x) w := by
  refine prolong_ind
    (fun w => fwdInner S T X r₂ x ((prolongGamma T S).map f |>.toFun w) =
      fwdInner S T X r₁ (powPullback X f x) w)
    (fun s t u => ?_) w
  change prolongMk T (prolong S X) s t (fun i => prolongMk S X r₂ ((S.map f).toFun (u i)) x) =
    prolongMk T (prolong S X) s t (fun i => prolongMk S X r₁ (u i) (powPullback X f x))
  exact congrArg (prolongMk T (prolong S X) s t) (funext fun i => prolongMk_map S X f (u i) x)

private def fwdSmash (S T : GammaSpace) (X : PointedTop) (r : ℕ) :
    smash ((prolongGamma T S).obj r) (powSpace X r) → prolong T (prolong S X) :=
  Quot.lift (fun p => fwdInner S T X r p.2 p.1)
    (fun _ _ hpq =>
      Or.elim hpq (fun h => congrArg (fun p => fwdInner S T X r p.2 p.1) h)
        (fun hb =>
          let go : ∀ p : ((prolongGamma T S).obj r) × (powSpace X r),
              IsBasePair ((prolongGamma T S).obj r) (powSpace X r) p →
              fwdInner S T X r p.2 p.1 = (prolong T (prolong S X)).pt :=
            fun p hp => Or.elim hp
              (fun h1 => Eq.trans (congrArg (fwdInner S T X r p.2) h1) (fwdInner_pt S T X r p.2))
              (fun h2 => Eq.trans (congrArg (fun y => fwdInner S T X r y p.1) h2)
                (fwdInner_pt_right S T X r p.1))
          Eq.trans (go _ hb.1) (Eq.symm (go _ hb.2))))

private def fwdWedge (S T : GammaSpace) (X : PointedTop) :
    wedge (fun r => smash ((prolongGamma T S).obj r) (powSpace X r)) → prolong T (prolong S X) :=
  Quot.lift (fun p => fwdSmash S T X p.1 p.2)
    (fun p q hpq =>
      Or.elim hpq (fun h => congrArg (fun z => fwdSmash S T X z.1 z.2) h)
        (fun hb =>
          Eq.trans
            (Eq.trans (congrArg (fwdSmash S T X p.1) hb.1) (fwdInner_pt S T X p.1 (fun _ => X.pt)))
            (Eq.symm (Eq.trans (congrArg (fwdSmash S T X q.1) hb.2)
              (fwdInner_pt S T X q.1 (fun _ => X.pt))))))

private def fwdFun (S T : GammaSpace) (X : PointedTop) :
    prolong (prolongGamma T S) X → prolong T (prolong S X) :=
  Quot.lift (fwdWedge S T X)
    (fun _ _ huv =>
      Exists.elim huv fun _ hr => Exists.elim hr fun _ hs => Exists.elim hs fun f hf =>
        Exists.elim hf fun a ha => Exists.elim ha fun x hx =>
          Eq.trans (congrArg (fwdWedge S T X) hx.1)
            (Eq.trans (fwdInner_map S T X f a x) (Eq.symm (congrArg (fwdWedge S T X) hx.2))))

private lemma fwdFun_mk (S T : GammaSpace) (X : PointedTop) (r s : ℕ)
    (t : T.obj s) (u : Fin s → S.obj r) (x : Fin r → X) :
    fwdFun S T X (prolongMk (prolongGamma T S) X r (prolongMk T (S.obj r) s t u) x) =
      prolongMk T (prolong S X) s t (fun i => prolongMk S X r (u i) x) :=
  rfl

private lemma fwd_continuous (S T : GammaSpace) (X : PointedTop) :
    Continuous (fwdFun S T X) := by
  let R := prolongGamma T S
  refine (isQuot_cont_iff (isQuotientMap_rawMk R X)).mpr ?_
  have hsig : @Continuous (RawTriple R X) (prolong T (prolong S X))
      (rawTripleTop R X) (prolong T (prolong S X)).top (fwdFun S T X ∘ rawMk R X) :=
    (@continuous_sigma_iff (prolong T (prolong S X)) ℕ
      (fun r => (R.obj r) × (Fin r → X)) (fun r => (kProd (R.obj r) (powSpace X r)).top)
      (prolong T (prolong S X)).top (fwdFun S T X ∘ rawMk R X)).mpr fun r => by
      haveI : @CompactlyGeneratedSpace (RawTriple T (S.obj r)) (rawTripleTop T (S.obj r)) :=
        rawTriple_cg T (S.obj r)
      have hq := @isQuotientMap_kProd_left (RawTriple T (S.obj r)) (R.obj r) (powSpace X r)
        (rawTripleTop T (S.obj r)) _ (R.obj r).top (powSpace X r).top (rawMk T (S.obj r))
        (isQuotientMap_rawMk T (S.obj r))
      refine (isQuot_cont_iff hq).mpr ?_
      have hdist := @continuous_kProd_sigma_inv ℕ (powSpace X r)
        (fun s => (T.obj s) × (Fin s → S.obj r))
        (fun s => (kProd (T.obj s) (powSpace (S.obj r) s)).top)
        (powSpace X r).top
      let g : (Σ s : ℕ, ((T.obj s) × (Fin s → S.obj r)) × (Fin r → X)) →
          prolong T (prolong S X) :=
        fun ⟨s, ⟨⟨t, u⟩, x⟩⟩ => prolongMk T (prolong S X) s t (fun i => prolongMk S X r (u i) x)
      have hg : @Continuous _ (prolong T (prolong S X))
          (@instTopologicalSpaceSigma ℕ _
            (fun s => kTop (((T.obj s) × (Fin s → S.obj r)) × (Fin r → X))
              (@instTopologicalSpaceProd _ _ (kProd (T.obj s) (powSpace (S.obj r) s)).top
                (powSpace X r).top))) _ g := by
        letI : ∀ s, TopologicalSpace (((T.obj s) × (Fin s → S.obj r)) × (Fin r → X)) :=
          fun s => kTop _ (@instTopologicalSpaceProd _ _
            (kProd (T.obj s) (powSpace (S.obj r) s)).top (powSpace X r).top)
        rw [continuous_sigma_iff]
        intro s
        have hraw_T : @Continuous ((T.obj s) × (Fin s → prolong S X)) (prolong T (prolong S X))
            (kProd (T.obj s) (powSpace (prolong S X) s)).top (prolong T (prolong S X)).top
            (fun p => prolongMk T (prolong S X) s p.1 p.2) :=
          cont_comp (tY := rawTripleTop T (prolong S X)) (g := rawMk T (prolong S X))
            (f := @Sigma.mk ℕ (fun n => (T.obj n) × (Fin n → prolong S X)) s)
            (isQuot_cont (isQuotientMap_rawMk T (prolong S X)))
            (@continuous_sigmaMk ℕ (fun n => (T.obj n) × (Fin n → prolong S X))
              (fun n => (kProd (T.obj n) (powSpace (prolong S X) n)).top) s)
        have hraw_S : @Continuous ((S.obj r) × (Fin r → X)) (prolong S X)
            (kProd (S.obj r) (powSpace X r)).top (prolong S X).top
            (fun p => prolongMk S X r p.1 p.2) :=
          cont_comp (tY := rawTripleTop S X) (g := rawMk S X)
            (f := @Sigma.mk ℕ (fun n => (S.obj n) × (Fin n → X)) r)
            (isQuot_cont (isQuotientMap_rawMk S X))
            (@continuous_sigmaMk ℕ (fun n => (S.obj n) × (Fin n → X))
              (fun n => (kProd (S.obj n) (powSpace X n)).top) r)
        refine cont_comp
          (tX := kTop (((T.obj s) × (Fin s → S.obj r)) × (Fin r → X))
            (@instTopologicalSpaceProd _ _ (kProd (T.obj s) (powSpace (S.obj r) s)).top
              (powSpace X r).top))
          (tY := (kProd (T.obj s) (powSpace (prolong S X) s)).top)
          (tZ := (prolong T (prolong S X)).top)
          (f := fun a => (a.1.1, fun i => prolongMk S X r (a.1.2 i) a.2))
          (g := fun p : (T.obj s) × (Fin s → prolong S X) =>
            prolongMk T (prolong S X) s p.1 p.2) hraw_T ?_
        let tDom := @instTopologicalSpaceProd ((T.obj s) × (Fin s → S.obj r)) (Fin r → X)
          (kProd (T.obj s) (powSpace (S.obj r) s)).top (powSpace X r).top
        refine @continuous_from_compactlyGenerated.{0} _ _ tDom
          (kProd (T.obj s) (powSpace (prolong S X) s)).top _ fun K γ => ?_
        refine (@continuous_from_compHaus_kTop_iff K ((T.obj s) × (Fin s → prolong S X)) _ _ _
          (@instTopologicalSpaceProd _ _ (T.obj s).top (powSpace (prolong S X) s).top) _).mpr ?_
        have htu : @Continuous K ((T.obj s) × (Fin s → S.obj r)) _
            (@instTopologicalSpaceProd _ _ (T.obj s).top (powSpace (S.obj r) s).top)
            (fun k => (γ k).1) :=
          cont_le_rng (kTop_le _ _)
            ((@continuous_fst _ _ (kProd (T.obj s) (powSpace (S.obj r) s)).top
              (powSpace X r).top).comp γ.2)
        have ht : @Continuous K (T.obj s) _ (T.obj s).top (fun k => (γ k).1.1) :=
          (@continuous_fst _ _ (T.obj s).top (powSpace (S.obj r) s).top).comp htu
        have hu : @Continuous K (Fin s → S.obj r) _
            (@Pi.topologicalSpace _ _ fun _ => (S.obj r).top) (fun k => (γ k).1.2) :=
          cont_le_rng (kTop_le _ _)
            ((@continuous_snd _ _ (T.obj s).top (powSpace (S.obj r) s).top).comp htu)
        have hx : @Continuous K (Fin r → X) _ (powSpace X r).top (fun k => (γ k).2) :=
          (@continuous_snd _ _ (kProd (T.obj s) (powSpace (S.obj r) s)).top
            (powSpace X r).top).comp γ.2
        have hvec : @Continuous K (Fin s → prolong S X) _ (powSpace (prolong S X) s).top
            (fun k i => prolongMk S X r ((γ k).1.2 i) (γ k).2) :=
          (@continuous_from_compHaus_kTop_iff K (Fin s → prolong S X) _ _ _
            (@Pi.topologicalSpace _ _ fun _ => (prolong S X).top) _).mpr <|
            (@continuous_pi_iff K (Fin s) (fun _ => prolong S X) inferInstance
              (fun _ => (prolong S X).top) _).mpr fun i =>
              cont_comp
                (tX := inferInstance)
                (tY := (kProd (S.obj r) (powSpace X r)).top)
                (tZ := (prolong S X).top)
                (g := fun p : (S.obj r) × (Fin r → X) => prolongMk S X r p.1 p.2)
                hraw_S
                ((@continuous_from_compHaus_kTop_iff K ((S.obj r) × (Fin r → X)) _ _ _
                  (@instTopologicalSpaceProd _ _ (S.obj r).top (powSpace X r).top) _).mpr
                  (cont_prodMk
                    (cont_comp (@continuous_apply (Fin s) (fun _ => S.obj r)
                      (fun _ => (S.obj r).top) i) hu) hx))
        exact cont_prodMk ht hvec
      change @Continuous (RawTriple T (S.obj r) × (powSpace X r)) (prolong T (prolong S X))
          (kTop (RawTriple T (S.obj r) × (powSpace X r))
            (@instTopologicalSpaceProd _ _ (rawTripleTop T (S.obj r)) (powSpace X r).top))
          (prolong T (prolong S X)).top (g ∘ fun p => ⟨p.1.1, (p.1.2, p.2)⟩)
      exact cont_comp hg hdist
  exact hsig

/-! ### Part 5: Inverse map `T̂(Ŝ(X)) → R̂(X)` -/

private noncomputable def bwdRaw (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (r : Fin s → ℕ) (u : ∀ i : Fin s, S.obj (r i)) (x : ∀ i : Fin s, Fin (r i) → X) :
    prolong (prolongGamma T S) X :=
  prolongMk (prolongGamma T S) X (blockLen r)
    (prolongMk T (S.obj (blockLen r)) s t (fun i => (S.map (blockIn r i)).toFun (u i)))
    (blockPaste r x)

private lemma bwdRaw_eq {S T : GammaSpace} {X : PointedTop} {s : ℕ} {t : T.obj s}
    {r₁ r₂ : Fin s → ℕ} {u₁ : ∀ i, S.obj (r₁ i)} {u₂ : ∀ i, S.obj (r₂ i)}
    {x₁ : ∀ i, Fin (r₁ i) → X} {x₂ : ∀ i, Fin (r₂ i) → X}
    (hr : r₁ = r₂) (hu : ∀ i, HEq (u₁ i) (u₂ i))
    (hx : ∀ i a₁ a₂, HEq a₁ a₂ → x₁ i a₁ = x₂ i a₂) :
    bwdRaw S T X s t r₁ u₁ x₁ = bwdRaw S T X s t r₂ u₂ x₂ := by
  subst hr
  have hu' : u₁ = u₂ := funext fun i => eq_of_heq (hu i)
  have hx' : x₁ = x₂ := funext fun i => funext fun a => hx i a a HEq.rfl
  subst hu'; subst hx'; rfl

private lemma bwdRaw_drop_base (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (r : Fin s → ℕ) (u : ∀ i : Fin s, S.obj (r i)) (x : ∀ i : Fin s, Fin (r i) → X)
    (k : Fin s) (hb : IsBasePair (S.obj (r k)) (powSpace X (r k)) (u k, x k)) :
    let r₀ := Function.update r k 0
    bwdRaw S T X s t r u x =
      bwdRaw S T X s t r₀
        (fun i => if h : i = k then (S.obj (r₀ i)).pt
          else cast (congrArg (fun n => (S.obj n : Type)) (Function.update_of_ne h 0 r).symm)
            (u i))
        (fun i a => if h : i = k then X.pt
          else x i (cast (congrArg Fin (Function.update_of_ne h 0 r)) a)) := by
  dsimp only
  let r₀ := Function.update r k 0
  let u₀ : ∀ i : Fin s, S.obj (r₀ i) := fun i =>
    if h : i = k then (S.obj (r₀ i)).pt
    else cast (congrArg (fun n => (S.obj n : Type)) (Function.update_of_ne h 0 r).symm) (u i)
  let x₀ : ∀ i : Fin s, Fin (r₀ i) → X := fun i a =>
    if h : i = k then X.pt
    else x i (cast (congrArg Fin (Function.update_of_ne h 0 r)) a)
  let d := blockDrop r k
  let e : GammaHom (blockLen r₀) (blockLen r) :=
    { toFun := fun o => o.bind fun m =>
        let p := (blockEquiv r₀).symm m
        if h : p.1 = k then none
        else some (blockEquiv r ⟨p.1, cast (congrArg Fin (Function.update_of_ne h 0 r)) p.2⟩)
      map_none := rfl }
  have hmap_d : ∀ i : Fin s,
      (S.map d).toFun ((S.map (blockIn r i)).toFun (u i)) =
        (S.map (blockIn r₀ i)).toFun (u₀ i) := by
    intro i
    rw [← S.map_comp]
    by_cases h : i = k
    · subst h
      have hc : d.comp (blockIn r i) = ⟨fun _ => none, rfl⟩ := by
        apply gammaHom_ext; intro o
        cases o with
        | none => rfl
        | some z =>
          let F : (Σ j : Fin s, Fin (r j)) → Option (Fin (blockLen r₀)) := fun p =>
            if h' : p.1 = i then none
            else some (blockEquiv r₀
              ⟨p.1, cast (congrArg Fin (Function.update_of_ne h' 0 r).symm) p.2⟩)
          have hval : F ((blockEquiv r).symm (blockEquiv r ⟨i, z⟩)) = F ⟨i, z⟩ :=
            congrArg F (Equiv.symm_apply_apply (blockEquiv r) ⟨i, z⟩)
          refine hval.trans ?_
          dsimp only [F]
          exact dif_pos rfl
      rw [hc, map_const_none]
      dsimp only [u₀]
      rw [dif_pos rfl, (S.map (blockIn r₀ i)).map_pt]
    · have hne : r i = r₀ i := (Function.update_of_ne h 0 r).symm
      have hc : d.comp (blockIn r i) = (blockIn r₀ i).comp (castGammaHom hne) := by
        apply gammaHom_ext; intro o
        cases o with
        | none => rfl
        | some z =>
          let F : (Σ j : Fin s, Fin (r j)) → Option (Fin (blockLen r₀)) := fun p =>
            if h' : p.1 = k then none
            else some (blockEquiv r₀
              ⟨p.1, cast (congrArg Fin (Function.update_of_ne h' 0 r).symm) p.2⟩)
          have hval : F ((blockEquiv r).symm (blockEquiv r ⟨i, z⟩)) = F ⟨i, z⟩ :=
            congrArg F (Equiv.symm_apply_apply (blockEquiv r) ⟨i, z⟩)
          refine hval.trans ?_
          dsimp only [F]
          rw [dif_neg h]
          rfl
      rw [hc, S.map_comp, map_castGammaHom]
      simp only [u₀, dif_neg h]
  have hmap_e : ∀ i : Fin s,
      (S.map e).toFun ((S.map (blockIn r₀ i)).toFun (u₀ i)) =
        if i = k then (S.obj (blockLen r)).pt else (S.map (blockIn r i)).toFun (u i) := by
    intro i
    by_cases h : i = k
    · subst h
      dsimp only [u₀]
      rw [dif_pos rfl, if_pos rfl, (S.map (blockIn r₀ i)).map_pt, (S.map e).map_pt]
    · rw [← S.map_comp, if_neg h]
      have hne : r₀ i = r i := Function.update_of_ne h 0 r
      have hc : e.comp (blockIn r₀ i) = (blockIn r i).comp (castGammaHom hne) := by
        apply gammaHom_ext; intro o
        cases o with
        | none => rfl
        | some z =>
          let F : (Σ j : Fin s, Fin (r₀ j)) → Option (Fin (blockLen r)) := fun p =>
            if h' : p.1 = k then none
            else some (blockEquiv r
              ⟨p.1, cast (congrArg Fin (Function.update_of_ne h' 0 r)) p.2⟩)
          have hval : F ((blockEquiv r₀).symm (blockEquiv r₀ ⟨i, z⟩)) = F ⟨i, z⟩ :=
            congrArg F (Equiv.symm_apply_apply (blockEquiv r₀) ⟨i, z⟩)
          refine hval.trans ?_
          dsimp only [F]
          rw [dif_neg h]
          rfl
      rw [hc, S.map_comp, map_castGammaHom]
      congr 1
      simp only [u₀, dif_neg h]
      have hcc : ∀ (a b : ℕ) (hab : a = b) (v : S.obj a),
          cast (congrArg (fun n => (S.obj n : Type)) hab.symm)
            (cast (congrArg (fun n => (S.obj n : Type)) hab) v) = v := by
        rintro a _ rfl v; rfl
      exact hcc (r i) (r₀ i) hne.symm (u i)
  rcases hb with hu | hx
  · change u k = (S.obj (r k)).pt at hu
    have hstep : ∀ i : Fin s,
        (S.map (blockIn r i)).toFun (u i) =
          (S.map e).toFun ((S.map (blockIn r₀ i)).toFun (u₀ i)) := by
      intro i
      rw [hmap_e i]
      by_cases h : i = k
      · subst h; rw [if_pos rfl, hu, (S.map _).map_pt]
      · rw [if_neg h]
    have hpb : powPullback X e (blockPaste r x) = blockPaste r₀ x₀ := by
      funext m
      dsimp only [powPullback, e, blockPaste, x₀, Option.bind_some]
      split_ifs with h
      · rfl
      · let G : (Σ j : Fin s, Fin (r j)) → X := fun p => x p.1 p.2
        have hG : G ((blockEquiv r).symm (blockEquiv r
            ⟨((blockEquiv r₀).symm m).1,
              cast (congrArg Fin (Function.update_of_ne h 0 r))
                ((blockEquiv r₀).symm m).2⟩)) =
          G ⟨((blockEquiv r₀).symm m).1,
            cast (congrArg Fin (Function.update_of_ne h 0 r))
              ((blockEquiv r₀).symm m).2⟩ :=
          congrArg G (Equiv.symm_apply_apply (blockEquiv r) _)
        refine hG.trans ?_
        dsimp only [G, x₀]
    unfold bwdRaw
    change prolongMk (prolongGamma T S) X (blockLen r)
        (prolongMk T (S.obj (blockLen r)) s t (fun i => (S.map (blockIn r i)).toFun (u i)))
        (blockPaste r x) =
      prolongMk (prolongGamma T S) X (blockLen r₀)
        (prolongMk T (S.obj (blockLen r₀)) s t (fun i => (S.map (blockIn r₀ i)).toFun (u₀ i)))
        (blockPaste r₀ x₀)
    have hlhs : (fun i => (S.map (blockIn r i)).toFun (u i)) =
        fun i => (S.map e).toFun ((S.map (blockIn r₀ i)).toFun (u₀ i)) := funext hstep
    rw [hlhs]
    have hm := prolongMk_map (prolongGamma T S) X e
      (prolongMk T (S.obj (blockLen r₀)) s t (fun i => (S.map (blockIn r₀ i)).toFun (u₀ i)))
      (blockPaste r x)
    rw [hpb] at hm
    exact hm
  · change x k = fun _ => X.pt at hx
    have hpb : blockPaste r x = powPullback X d (blockPaste r₀ x₀) := by
      funext m
      dsimp only [powPullback, d, blockDrop, blockPaste, x₀, Option.bind_some]
      split_ifs with h
      · exact congrFun (h ▸ hx) _
      · have hcc : ∀ (a b : ℕ) (hab : a = b) (z : Fin a),
            cast (congrArg Fin hab.symm) (cast (congrArg Fin hab) z) = z := by
          rintro a _ rfl z; rfl
        let G : (Σ j : Fin s, Fin (r₀ j)) → X := fun p => x₀ p.1 p.2
        have hG : G ((blockEquiv r₀).symm (blockEquiv r₀
            ⟨((blockEquiv r).symm m).1,
              cast (congrArg Fin (Function.update_of_ne h 0 r).symm)
                ((blockEquiv r).symm m).2⟩)) =
          G ⟨((blockEquiv r).symm m).1,
            cast (congrArg Fin (Function.update_of_ne h 0 r).symm)
              ((blockEquiv r).symm m).2⟩ :=
          congrArg G (Equiv.symm_apply_apply (blockEquiv r₀) _)
        change x ((blockEquiv r).symm m).1 ((blockEquiv r).symm m).2 =
          G ((blockEquiv r₀).symm (blockEquiv r₀
            ⟨((blockEquiv r).symm m).1,
              cast (congrArg Fin (Function.update_of_ne h 0 r).symm)
                ((blockEquiv r).symm m).2⟩))
        rw [hG]
        dsimp only [G, x₀]
        rw [dif_neg h]
        exact congrArg (x ((blockEquiv r).symm m).1)
          (hcc (r ((blockEquiv r).symm m).1) (r₀ ((blockEquiv r).symm m).1)
            (Function.update_of_ne h 0 r).symm ((blockEquiv r).symm m).2).symm
    unfold bwdRaw
    rw [hpb]
    have hm := (prolongMk_map (prolongGamma T S) X d
      (prolongMk T (S.obj (blockLen r)) s t (fun i => (S.map (blockIn r i)).toFun (u i)))
      (blockPaste r₀ x₀)).symm
    refine hm.trans ?_
    change prolongMk (prolongGamma T S) X (blockLen r₀)
      (prolongMk T (S.obj (blockLen r₀)) s t
        (fun i => (S.map d).toFun ((S.map (blockIn r i)).toFun (u i)))) _ = _
    simp_rw [hmap_d]
    rfl

private lemma bwdRaw_congr_step (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (p : Fin s → RawTriple S X) (k : Fin s) (q₁ q₂ : RawTriple S X)
    (hq : rawMk S X q₁ = rawMk S X q₂) :
    bwdRaw S T X s t (fun i => (Function.update p k q₁ i).1)
      (fun i => (Function.update p k q₁ i).2.1)
      (fun i => (Function.update p k q₁ i).2.2) =
    bwdRaw S T X s t (fun i => (Function.update p k q₂ i).1)
      (fun i => (Function.update p k q₂ i).2.1)
      (fun i => (Function.update p k q₂ i).2.2) := by
  let F : RawTriple S X → prolong (prolongGamma T S) X := fun q =>
    bwdRaw S T X s t (fun i => (Function.update p k q i).1)
      (fun i => (Function.update p k q i).2.1)
      (fun i => (Function.update p k q i).2.2)
  have hbase : ∀ q : RawTriple S X, IsBasePair (S.obj q.1) (powSpace X q.1) q.2 →
      F q = F ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ := by
    intro q hb
    have hbq : IsBasePair
        (S.obj (Function.update p k q k).1)
        (powSpace X (Function.update p k q k).1)
        ((Function.update p k q k).2.1, (Function.update p k q k).2.2) := by
      rw [Function.update_self]; exact hb
    have h1 := bwdRaw_drop_base S T X s t (fun i => (Function.update p k q i).1)
      (fun i => (Function.update p k q i).2.1) (fun i => (Function.update p k q i).2.2) k hbq
    have h2 := bwdRaw_drop_base S T X s t
      (fun i => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i).1)
      (fun i => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i).2.1)
      (fun i => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i).2.2) k
      (Or.inl (by
        have hval := Function.update_self k (⟨0, ((S.obj 0).pt, Fin.elim0)⟩ : RawTriple S X) p
        rw [hval]))
    have hreq : Function.update (fun i => (Function.update p k q i).1) k 0 =
        Function.update
          (fun i => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i).1) k 0 := by
      funext i; by_cases h : i = k
      · subst h; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne h,
          Function.update_of_ne h, Function.update_of_ne h]
    dsimp only [F]
    dsimp only at h1 h2
    rw [h1, h2]
    refine bwdRaw_eq hreq (fun i => ?_) (fun i a₁ a₂ ha => ?_)
    · by_cases h : i = k
      · subst h
        simp only [dite_true]
        have h1' : (Function.update (fun j => (Function.update p i q j).1) i 0) i = 0 :=
          Function.update_self i 0 _
        have h2' : (Function.update
            (fun j => (Function.update p i ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ j).1) i 0) i = 0 :=
          Function.update_self i 0 _
        have : ∀ (a b : ℕ) (hab : a = b), HEq (S.obj a).pt (S.obj b).pt := by
          rintro a _ rfl; rfl
        exact this _ _ (h1'.trans h2'.symm)
      · simp only [dif_neg h]
        have h1' : (Function.update p k q i) = p i := Function.update_of_ne h q p
        have h2' : (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i) = p i :=
          Function.update_of_ne h _ p
        have hcc : ∀ (a b : ℕ) (hab : a = b) (v : S.obj a),
            HEq (cast (congrArg (fun n => (S.obj n : Type)) hab) v) v := by
          rintro a _ rfl v; rfl
        have hpiS : ∀ (x₁ x₂ : RawTriple S X), x₁ = x₂ → HEq x₁.2.1 x₂.2.1 := by
          rintro x _ rfl; rfl
        exact (hcc _ _ (Function.update_of_ne h 0
              (fun j => (Function.update p k q j).1)).symm _).trans
          ((hpiS _ _ (h1'.trans h2'.symm)).trans
            (hcc _ _ (Function.update_of_ne h 0
              (fun j => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ j).1)).symm _).symm)
    · by_cases h : i = k
      · subst h; simp only [dite_true]
      · simp only [dif_neg h]
        have h1' : (Function.update p k q i) = p i := Function.update_of_ne h q p
        have h2' : (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ i) = p i :=
          Function.update_of_ne h _ p
        have hpi : ∀ (x₁ x₂ : RawTriple S X) (hx : x₁ = x₂) (b₁ : Fin x₁.1) (b₂ : Fin x₂.1),
            HEq b₁ b₂ → x₁.2.2 b₁ = x₂.2.2 b₂ := by
          rintro x _ rfl b _ hb; rw [eq_of_heq hb]
        have hcc : ∀ (a b : ℕ) (hab : a = b) (z : Fin a),
            HEq (cast (congrArg Fin hab) z) z := by
          rintro a _ rfl z; rfl
        exact hpi _ _ (h1'.trans h2'.symm) _ _
          ((hcc _ _ (Function.update_of_ne h 0
              (fun j => (Function.update p k q j).1)) a₁).trans
            (ha.trans (hcc _ _ (Function.update_of_ne h 0
              (fun j => (Function.update p k ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ j).1)) a₂).symm))
  let Fsmash : ∀ r : ℕ, smash (S.obj r) (powSpace X r) → prolong (prolongGamma T S) X :=
    fun r => Quot.lift (fun z => F ⟨r, z⟩) fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · exact (hbase ⟨r, a⟩ ha).trans (hbase ⟨r, b⟩ hb).symm
  let Fwedge : wedge (fun r => smash (S.obj r) (powSpace X r)) → prolong (prolongGamma T S) X :=
    Quot.lift (fun z => Fsmash z.1 z.2) fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · have ga : Fsmash a.1 a.2 = F ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ := by
          rw [ha]; exact hbase ⟨a.1, ((S.obj a.1).pt, fun _ => X.pt)⟩ (Or.inl rfl)
        have gb : Fsmash b.1 b.2 = F ⟨0, ((S.obj 0).pt, Fin.elim0)⟩ := by
          rw [hb]; exact hbase ⟨b.1, ((S.obj b.1).pt, fun _ => X.pt)⟩ (Or.inl rfl)
        exact ga.trans gb.symm
  let Fprol : prolong S X → prolong (prolongGamma T S) X :=
    Quot.lift Fwedge fun u v huv => by
      rcases huv with ⟨r₁, r₂, f, a, y, rfl, rfl⟩
      change F ⟨r₂, ((S.map f).toFun a, y)⟩ = F ⟨r₁, (a, powPullback X f y)⟩
      let R₁ := fun i => (Function.update p k ⟨r₁, (a, powPullback X f y)⟩ i).1
      let u₁ : ∀ i, S.obj (R₁ i) :=
        fun i => (Function.update p k ⟨r₁, (a, powPullback X f y)⟩ i).2.1
      let x₁ : ∀ i, Fin (R₁ i) → X := fun i =>
        (Function.update p k ⟨r₁, (a, powPullback X f y)⟩ i).2.2
      let R₂ := Function.update R₁ k r₂
      have hk1 : R₁ k = r₁ := by simp [R₁]
      have hk2 : R₂ k = r₂ := by simp [R₂]
      let f' : GammaHom (R₁ k) r₂ := f.comp (castGammaHom hk1)
      let c := blockCongr R₁ k r₂ f'
      have hR₂ : R₂ = fun i => (Function.update p k ⟨r₂, ((S.map f).toFun a, y)⟩ i).1 := by
        funext i; by_cases h : i = k <;> simp [R₂, R₁, h]
      let u₂ : ∀ i, S.obj (R₂ i) := fun i =>
        if h : i = k then cast (by simp [R₂, h]) ((S.map f).toFun a)
        else cast (by simp [R₂, h]) (u₁ i)
      let x₂ : ∀ i, Fin (R₂ i) → X := fun i b =>
        if h : i = k then y (cast (by simp [R₂, h]) b)
        else x₁ i (cast (by simp [R₂, h]) b)
      have hccS : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (v : S.obj m₁),
          HEq (cast (congrArg (fun n => (S.obj n : Type)) hm) v) v := by
        rintro m _ rfl v; rfl
      have hccF : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : Fin m₁),
          HEq (cast (congrArg Fin hm) z) z := by
        rintro m _ rfl z; rfl
      have hF₂ : F ⟨r₂, ((S.map f).toFun a, y)⟩ = bwdRaw S T X s t R₂ u₂ x₂ := by
        dsimp only [F]
        refine bwdRaw_eq hR₂.symm (fun i => ?_) (fun i b₁ b₂ hb => ?_)
        have hfst : ∀ (q₁ q₂ : RawTriple S X), q₁ = q₂ → HEq q₁.2.1 q₂.2.1 := by
          rintro q _ rfl; rfl
        · by_cases h : i = k
          · subst h; simp only [u₂, dite_true]
            have hcc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (v : S.obj m₁),
                HEq v (cast (congrArg (fun n => (S.obj n : Type)) hm) v) := by
              rintro m _ rfl v; rfl
            exact (hfst _ _ (Function.update_self i (⟨r₂, ((S.map f).toFun a, y)⟩ :
              RawTriple S X) p)).trans (hcc r₂ (R₂ i) (by simp [R₂]) ((S.map f).toFun a))
          · simp only [u₂, u₁, dif_neg h]
            have hcc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (v : S.obj m₁),
                HEq v (cast (congrArg (fun n => (S.obj n : Type)) hm) v) := by
              rintro m _ rfl v; rfl
            exact (hfst _ _ ((Function.update_of_ne h
                (⟨r₂, ((S.map f).toFun a, y)⟩ : RawTriple S X) p).trans
              (Function.update_of_ne h
                (⟨r₁, (a, powPullback X f y)⟩ : RawTriple S X) p).symm)).trans
              (hcc (R₁ i) (R₂ i) (Function.update_of_ne h r₂ R₁).symm (u₁ i))
        · have hpiX : ∀ (q₁ q₂ : RawTriple S X) (hq : q₁ = q₂) (c₁ : Fin q₁.1) (c₂ : Fin q₂.1),
              HEq c₁ c₂ → q₁.2.2 c₁ = q₂.2.2 c₂ := by
            rintro q _ rfl c _ hc; rw [eq_of_heq hc]
          have hcc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : Fin m₁),
              HEq (cast (congrArg Fin hm) z) z := by rintro m _ rfl z; rfl
          by_cases h : i = k
          · subst h; simp only [x₂, dite_true]
            exact hpiX _ _ (Function.update_self i (⟨r₂, ((S.map f).toFun a, y)⟩ :
              RawTriple S X) p) b₁ (cast (congrArg Fin (by simp [R₂] : R₂ i = r₂)) b₂)
              (hb.trans (hcc (R₂ i) r₂ (by simp [R₂]) b₂).symm)
          · simp only [x₂, x₁, dif_neg h]
            have hupd := (Function.update_of_ne h
                (⟨r₂, ((S.map f).toFun a, y)⟩ : RawTriple S X) p).trans
              (Function.update_of_ne h
                (⟨r₁, (a, powPullback X f y)⟩ : RawTriple S X) p).symm
            exact hpiX _ _ hupd b₁
              (cast (congrArg Fin (Function.update_of_ne h r₂ R₁)) b₂)
              (hb.trans (hcc (R₂ i) (R₁ i) (Function.update_of_ne h r₂ R₁) b₂).symm)
      have hmap_c : ∀ i : Fin s,
          (S.map c).toFun ((S.map (blockIn R₁ i)).toFun (u₁ i)) =
            (S.map (blockIn R₂ i)).toFun (u₂ i) := by
        intro i
        rw [← S.map_comp]
        by_cases h : i = k
        · subst h
          have hc : c.comp (blockIn R₁ i) =
              ((blockIn R₂ i).comp (castGammaHom hk2.symm)).comp f' := by
            apply gammaHom_ext; intro o
            cases o with
            | none =>
              change (c.comp (blockIn R₁ i)).toFun none =
                (((blockIn R₂ i).comp (castGammaHom hk2.symm)).comp f').toFun none
              rw [(c.comp (blockIn R₁ i)).map_none,
                (((blockIn R₂ i).comp (castGammaHom hk2.symm)).comp f').map_none]
            | some z =>
              let F : (Σ j : Fin s, Fin (R₁ j)) → Option (Fin (blockLen R₂)) := fun p =>
                if h' : p.1 = i then
                  (f'.toFun (some (cast (congrArg (fun j => Fin (R₁ j)) h') p.2))).map fun b =>
                    blockEquiv R₂ ⟨i, cast (congrArg Fin hk2.symm) b⟩
                else some (blockEquiv R₂
                  ⟨p.1, cast (congrArg Fin (Function.update_of_ne h' r₂ R₁).symm) p.2⟩)
              have hval : F ((blockEquiv R₁).symm (blockEquiv R₁ ⟨i, z⟩)) = F ⟨i, z⟩ :=
                congrArg F (Equiv.symm_apply_apply (blockEquiv R₁) ⟨i, z⟩)
              refine hval.trans ?_
              dsimp only [F, GammaHom.comp, Function.comp_apply, blockIn, castGammaHom]
              rw [dif_pos rfl, Option.map_map]
              congr 1
          rw [hc, S.map_comp, S.map_comp, map_castGammaHom]
          congr 1
          have huf : (S.map f').toFun (u₁ i) = (S.map f).toFun a := by
            dsimp only [f']
            rw [S.map_comp, map_castGammaHom]
            have hcast : ∀ (q₁ q₂ : RawTriple S X) (hq : q₁ = q₂),
                cast (congrArg (fun n => (S.obj n : Type)) (congrArg Sigma.fst hq)) q₁.2.1 =
                  q₂.2.1 := by rintro q _ rfl; rfl
            have hval : (⟨R₁ i, (u₁ i, x₁ i)⟩ : RawTriple S X) = ⟨r₁, (a, powPullback X f y)⟩ :=
              Function.update_self i ⟨r₁, (a, powPullback X f y)⟩ p
            exact congrArg (S.map f).toFun (hcast _ _ hval)
          rw [huf]
          simp only [u₂, dite_true]
        · have hne : R₁ i = R₂ i := (Function.update_of_ne h r₂ R₁).symm
          have hc : c.comp (blockIn R₁ i) = (blockIn R₂ i).comp (castGammaHom hne) := by
            apply gammaHom_ext; intro o
            cases o with
            | none => rfl
            | some z =>
              let F : (Σ j : Fin s, Fin (R₁ j)) → Option (Fin (blockLen R₂)) := fun p =>
                if h' : p.1 = k then
                  (f'.toFun (some (cast (congrArg (fun j => Fin (R₁ j)) h') p.2))).map fun b =>
                    blockEquiv R₂ ⟨k, cast (congrArg Fin hk2.symm) b⟩
                else some (blockEquiv R₂
                  ⟨p.1, cast (congrArg Fin (Function.update_of_ne h' r₂ R₁).symm) p.2⟩)
              have hval : F ((blockEquiv R₁).symm (blockEquiv R₁ ⟨i, z⟩)) = F ⟨i, z⟩ :=
                congrArg F (Equiv.symm_apply_apply (blockEquiv R₁) ⟨i, z⟩)
              refine hval.trans ?_
              dsimp only [F]
              rw [dif_neg h]
              rfl
          rw [hc, S.map_comp, map_castGammaHom]
          simp only [u₂, dif_neg h]
      have hpb : powPullback X c (blockPaste R₂ x₂) = blockPaste R₁ x₁ := by
        funext m
        dsimp only [powPullback, c, blockCongr, blockPaste, x₂, Option.bind_some]
        set q := (blockEquiv R₁).symm m
        let G : (Σ j : Fin s, Fin (R₂ j)) → X := fun p => x₂ p.1 p.2
        by_cases h : q.1 = k
        · rw [dif_pos h]
          have hval : (⟨R₁ k, (u₁ k, x₁ k)⟩ : RawTriple S X) = ⟨r₁, (a, powPullback X f y)⟩ :=
            Function.update_self k ⟨r₁, (a, powPullback X f y)⟩ p
          have hq1 : ∀ (q₁ q₂ : RawTriple S X) (hq : q₁ = q₂) (z : Fin q₁.1),
              q₁.2.2 z = q₂.2.2 (cast (congrArg Fin (congrArg Sigma.fst hq)) z) := by
            rintro q' _ rfl z; rfl
          have hstep1 : x₁ q.1 q.2 = x₁ k (cast (congrArg (fun j => Fin (R₁ j)) h) q.2) := by
            rcases q with ⟨j, w⟩; dsimp only at h ⊢; subst h; rfl
          have hstep2 : x₁ k (cast (congrArg (fun j => Fin (R₁ j)) h) q.2) =
              powPullback X f y (cast (congrArg Fin hk1)
                (cast (congrArg (fun j => Fin (R₁ j)) h) q.2)) :=
            hq1 _ _ hval _
          rw [hstep1.trans hstep2]
          dsimp only [f', GammaHom.comp, Function.comp_apply, castGammaHom, powPullback]
          simp only [Option.map_some]
          cases hf : f.toFun (some (cast (congrArg Fin hk1)
              (cast (congrArg (fun j => Fin (R₁ j)) h) q.2))) with
          | none => rfl
          | some b =>
            simp only [Option.map_some]
            have hG : G ((blockEquiv R₂).symm (blockEquiv R₂
                ⟨k, cast (congrArg Fin hk2.symm) b⟩)) =
              G ⟨k, cast (congrArg Fin hk2.symm) b⟩ :=
              congrArg G (Equiv.symm_apply_apply (blockEquiv R₂) _)
            refine hG.trans ?_
            dsimp only [G, x₂]
            rw [dif_pos rfl]
            have hcc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : Fin m₁),
                cast (congrArg Fin hm.symm) (cast (congrArg Fin hm) z) = z := by
              rintro m' _ rfl z; rfl
            exact congrArg y (hcc r₂ (R₂ k) hk2.symm b)
        · rw [dif_neg h]
          have hG : G ((blockEquiv R₂).symm (blockEquiv R₂
              ⟨q.1, cast (congrArg Fin (Function.update_of_ne h r₂ R₁).symm) q.2⟩)) =
            G ⟨q.1, cast (congrArg Fin (Function.update_of_ne h r₂ R₁).symm) q.2⟩ :=
            congrArg G (Equiv.symm_apply_apply (blockEquiv R₂) _)
          refine hG.trans ?_
          dsimp only [G, x₂]
          rw [dif_neg h]
          have hcc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : Fin m₁),
              cast (congrArg Fin hm.symm) (cast (congrArg Fin hm) z) = z := by
            rintro m' _ rfl z; rfl
          exact congrArg (x₁ q.1) (hcc (R₁ q.1) (R₂ q.1) (Function.update_of_ne h r₂ R₁).symm q.2)
      rw [hF₂]
      change bwdRaw S T X s t R₂ u₂ x₂ = bwdRaw S T X s t R₁ u₁ x₁
      unfold bwdRaw
      have hlhs : (fun i => (S.map (blockIn R₂ i)).toFun (u₂ i)) =
          fun i => (S.map c).toFun ((S.map (blockIn R₁ i)).toFun (u₁ i)) :=
        funext fun i => (hmap_c i).symm
      rw [hlhs]
      have hm := prolongMk_map (prolongGamma T S) X c
        (prolongMk T (S.obj (blockLen R₁)) s t (fun i => (S.map (blockIn R₁ i)).toFun (u₁ i)))
        (blockPaste R₂ x₂)
      rw [hpb] at hm
      exact hm
  exact congrArg Fprol hq

private lemma bwdRaw_congr (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (p₁ p₂ : Fin s → RawTriple S X) (hp : ∀ i : Fin s, rawMk S X (p₁ i) = rawMk S X (p₂ i)) :
    bwdRaw S T X s t (fun i => (p₁ i).1) (fun i => (p₁ i).2.1) (fun i => (p₁ i).2.2) =
    bwdRaw S T X s t (fun i => (p₂ i).1) (fun i => (p₂ i).2.1) (fun i => (p₂ i).2.2) := by
  let mix : ℕ → Fin s → RawTriple S X := fun m i => if i.1 < m then p₂ i else p₁ i
  have hstep : ∀ m : ℕ, m < s →
      bwdRaw S T X s t (fun i => (mix m i).1) (fun i => (mix m i).2.1)
        (fun i => (mix m i).2.2) =
      bwdRaw S T X s t (fun i => (mix (m + 1) i).1) (fun i => (mix (m + 1) i).2.1)
        (fun i => (mix (m + 1) i).2.2) := by
    intro m hm
    let k : Fin s := ⟨m, hm⟩
    have hm1 : mix m = Function.update (mix m) k (p₁ k) := by
      funext i; by_cases h : i = k
      · subst h; simp [mix, k]
      · simp [h]
    have hm2 : mix (m + 1) = Function.update (mix m) k (p₂ k) := by
      funext i; by_cases h : i = k
      · subst h; simp [mix, k]
      · have hne : i.1 ≠ m := fun he => h (Fin.ext he)
        simp only [mix, Function.update_of_ne h]
        have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
        simp [hiff]
    rw [hm1, hm2]
    exact bwdRaw_congr_step S T X s t (mix m) k (p₁ k) (p₂ k) (hp k)
  have hall : ∀ m : ℕ, m ≤ s →
      bwdRaw S T X s t (fun i => (mix 0 i).1) (fun i => (mix 0 i).2.1)
        (fun i => (mix 0 i).2.2) =
      bwdRaw S T X s t (fun i => (mix m i).1) (fun i => (mix m i).2.1)
        (fun i => (mix m i).2.2) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  have h0 : mix 0 = p₁ := funext fun i => by simp [mix]
  have hs : mix s = p₂ := funext fun i => by simp [mix, i.2]
  have hres := hall s le_rfl
  rw [h0, hs] at hres
  exact hres

private noncomputable def bwdTuple (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (v : Fin s → prolong S X) : prolong (prolongGamma T S) X :=
  let p : Fin s → RawTriple S X := fun i =>
    Classical.choose (rawMk_surjective S X (v i))
  bwdRaw S T X s t (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2)

private lemma bwdTuple_mk (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s)
    (p : Fin s → RawTriple S X) :
    bwdTuple S T X s t (fun i => rawMk S X (p i)) =
      bwdRaw S T X s t (fun i => (p i).1) (fun i => (p i).2.1) (fun i => (p i).2.2) :=
  bwdRaw_congr S T X s t _ p fun i =>
    Classical.choose_spec (rawMk_surjective S X (rawMk S X (p i)))

private lemma bwdTuple_pt_left (S T : GammaSpace) (X : PointedTop) (s : ℕ)
    (v : Fin s → prolong S X) :
    bwdTuple S T X s (T.obj s).pt v = (prolong (prolongGamma T S) X).pt := by
  dsimp only [bwdTuple, bwdRaw]
  rw [prolongMk_pt_left T (S.obj _) s _]
  exact prolongMk_pt_left (prolongGamma T S) X _ _

private lemma bwdTuple_pt_right (S T : GammaSpace) (X : PointedTop) (s : ℕ) (t : T.obj s) :
    bwdTuple S T X s t (fun _ => (prolong S X).pt) = (prolong (prolongGamma T S) X).pt := by
  let p : Fin s → RawTriple S X := fun _ => ⟨0, ((S.obj 0).pt, Fin.elim0)⟩
  have hv : (fun _ : Fin s => (prolong S X).pt) = fun i => rawMk S X (p i) := rfl
  rw [hv, bwdTuple_mk]
  unfold bwdRaw
  have hx : blockPaste (X := X) (fun i => (p i).1) (fun i => (p i).2.2) = fun _ => X.pt :=
    funext fun m => Fin.elim0 ((blockEquiv (fun i => (p i).1)).symm m).2
  rw [hx]
  exact prolongMk_pt_right (prolongGamma T S) X _ _

private lemma bwdTuple_map (S T : GammaSpace) (X : PointedTop) {s₁ s₂ : ℕ} (g : GammaHom s₁ s₂)
    (t : T.obj s₁) (v : Fin s₂ → prolong S X) :
    bwdTuple S T X s₂ ((T.map g).toFun t) v =
      bwdTuple S T X s₁ t (powPullback (prolong S X) g v) := by
  choose p₂ hp₂ using fun j : Fin s₂ => rawMk_surjective S X (v j)
  let r₂ : Fin s₂ → ℕ := fun j => (p₂ j).1
  let r₁ : Fin s₁ → ℕ := reindexLen g r₂
  let p₁ : Fin s₁ → RawTriple S X := fun i =>
    match h : g.toFun (some i) with
    | none => ⟨0, ((S.obj 0).pt, Fin.elim0)⟩
    | some j => p₂ j
  have hp₁ : ∀ i : Fin s₁, rawMk S X (p₁ i) = powPullback (prolong S X) g v i := by
    intro i
    simp only [p₁, powPullback]
    cases h : g.toFun (some i) with
    | none => rfl
    | some j => exact hp₂ j
  have hv₂ : v = fun j => rawMk S X (p₂ j) := funext fun j => (hp₂ j).symm
  have hv₁ : powPullback (prolong S X) g v = fun i => rawMk S X (p₁ i) :=
    funext fun i => (hp₁ i).symm
  rw [hv₂, bwdTuple_mk]
  have hrw := bwdTuple_mk S T X s₁ t p₁
  rw [← hv₁, hv₂] at hrw
  rw [hrw]
  have hr₁ : (fun i => (p₁ i).1) = r₁ := by
    funext i; simp only [p₁, r₁, reindexLen, r₂]; cases g.toFun (some i) <;> rfl
  let u₁ : ∀ i : Fin s₁, S.obj (r₁ i) :=
    fun i => cast (congrArg (fun n => (S.obj n : Type)) (congrFun hr₁ i)) (p₁ i).2.1
  let x₁ : ∀ i : Fin s₁, Fin (r₁ i) → X :=
    fun i a => (p₁ i).2.2 (cast (congrArg Fin (congrFun hr₁ i).symm) a)
  have hrhs : bwdRaw S T X s₁ t (fun i => (p₁ i).1) (fun i => (p₁ i).2.1) (fun i => (p₁ i).2.2) =
      bwdRaw S T X s₁ t r₁ u₁ x₁ :=
    bwdRaw_eq hr₁
      (fun i => by
        have hcc : ∀ (a b : ℕ) (hab : a = b) (v : S.obj a),
            HEq v (cast (congrArg (fun n => (S.obj n : Type)) hab) v) := by
          rintro a _ rfl v; rfl
        exact hcc _ _ (congrFun hr₁ i) (p₁ i).2.1)
      (fun i a₁ a₂ ha => by
        have hcc : ∀ (a b : ℕ) (hab : a = b) (z : Fin a),
            HEq (cast (congrArg Fin hab) z) z := by rintro a _ rfl z; rfl
        exact congrArg (p₁ i).2.2
          (eq_of_heq (ha.trans (hcc _ _ (congrFun hr₁ i).symm a₂).symm)))
  rw [hrhs]
  let h := blockReindex g r₂
  have hpb : blockPaste r₁ x₁ = powPullback X h (blockPaste r₂ fun j => (p₂ j).2.2) := by
    funext m
    dsimp only [powPullback, h, blockReindex, blockPaste, x₁, Option.bind_some]
    set q := (blockEquiv r₁).symm m
    split
    · rename_i m' hm
      split at hm
      · rename_i hnone
        have h0 : r₁ q.1 = 0 := by
          dsimp only [r₁, reindexLen]
          split
          · rfl
          · rename_i j' h'; rw [hnone] at h'; cases h'
        exact Fin.elim0 (cast (congrArg Fin h0) q.2)
      · cases hm
    · rename_i m' hm
      split at hm
      · cases hm
      · rename_i j ho
        cases hm
        let G : (Σ j' : Fin s₂, Fin (r₂ j')) → X := fun p => (p₂ p.1).2.2 p.2
        have hG : G ((blockEquiv r₂).symm (blockEquiv r₂
            ⟨j, cast (congrArg Fin (reindexLen_some g r₂ q.1 j ho)) q.2⟩)) =
          G ⟨j, cast (congrArg Fin (reindexLen_some g r₂ q.1 j ho)) q.2⟩ :=
          congrArg G (Equiv.symm_apply_apply (blockEquiv r₂) _)
        refine Eq.trans ?_ hG.symm
        have hp1j : p₁ q.1 = p₂ j := by
          dsimp only [p₁]
          split
          · rename_i h'; rw [ho] at h'; cases h'
          · rename_i j' h'; rw [ho] at h'; cases h'; rfl
        have hq1 : ∀ (q₁ q₂ : RawTriple S X) (hq : q₁ = q₂) (z : Fin q₁.1),
            q₁.2.2 z = q₂.2.2 (cast (congrArg Fin (congrArg Sigma.fst hq)) z) := by
          rintro q' _ rfl z; rfl
        have hres := hq1 (p₁ q.1) (p₂ j) hp1j
          (cast (congrArg Fin (congrFun hr₁ q.1).symm) q.2)
        refine hres.trans ?_
        dsimp only [G]
        have hcc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (z : Fin a),
            cast (congrArg Fin h2) (cast (congrArg Fin h1) z) =
              cast (congrArg Fin (h1.trans h2)) z := by
          rintro a _ _ rfl rfl z; rfl
        exact congrArg (p₂ j).2.2
          (hcc (r₁ q.1) (p₁ q.1).1 (p₂ j).1 (congrFun hr₁ q.1).symm (congrArg Sigma.fst hp1j) q.2)
  have hmap : (fun i : Fin s₁ => (S.map h).toFun ((S.map (blockIn r₁ i)).toFun (u₁ i))) =
      powPullback (S.obj (blockLen r₂)) g (fun j => (S.map (blockIn r₂ j)).toFun (p₂ j).2.1) := by
    funext i
    rw [← S.map_comp]
    dsimp only [powPullback]
    rcases hgi : g.toFun (some i) with _ | j
    · have hconst : h.comp (blockIn r₁ i) = ⟨fun _ => none, rfl⟩ := by
        apply gammaHom_ext; intro z
        cases z with
        | none => rfl
        | some a =>
          let F : (Σ i' : Fin s₁, Fin (r₁ i')) → Option (Fin (blockLen r₂)) := fun p =>
            match h' : g.toFun (some p.1) with
            | none => none
            | some j' => some (blockEquiv r₂
                ⟨j', cast (congrArg Fin (reindexLen_some g r₂ p.1 j' h')) p.2⟩)
          have hval : F ((blockEquiv r₁).symm (blockEquiv r₁ ⟨i, a⟩)) = F ⟨i, a⟩ :=
            congrArg F (Equiv.symm_apply_apply (blockEquiv r₁) ⟨i, a⟩)
          refine hval.trans ?_
          dsimp only [F]
          split
          · rfl
          · rename_i j' h'; rw [hgi] at h'; cases h'
      rw [hconst, map_const_none]
    · have hrij : r₁ i = r₂ j := by simp [r₁, reindexLen, hgi]
      have hcomp : h.comp (blockIn r₁ i) = (blockIn r₂ j).comp (castGammaHom hrij) := by
        apply gammaHom_ext; intro z
        cases z with
        | none => rfl
        | some a =>
          let F : (Σ i' : Fin s₁, Fin (r₁ i')) → Option (Fin (blockLen r₂)) := fun p =>
            match h' : g.toFun (some p.1) with
            | none => none
            | some j' => some (blockEquiv r₂
                ⟨j', cast (congrArg Fin (reindexLen_some g r₂ p.1 j' h')) p.2⟩)
          have hval : F ((blockEquiv r₁).symm (blockEquiv r₁ ⟨i, a⟩)) = F ⟨i, a⟩ :=
            congrArg F (Equiv.symm_apply_apply (blockEquiv r₁) ⟨i, a⟩)
          refine hval.trans ?_
          dsimp only [F]
          split
          · rename_i h'; rw [hgi] at h'; cases h'
          · rename_i j' h'; rw [hgi] at h'; cases h'; rfl
      rw [hcomp, S.map_comp, map_castGammaHom]
      have hp1j : p₁ i = p₂ j := by
        dsimp only [p₁]
        split
        · rename_i h'; rw [hgi] at h'; cases h'
        · rename_i j' h'; rw [hgi] at h'; cases h'; rfl
      have hcast : ∀ (q₁ q₂ : RawTriple S X) (hq : q₁ = q₂),
          cast (congrArg (fun n => (S.obj n : Type)) (congrArg Sigma.fst hq)) q₁.2.1 =
            q₂.2.1 := by rintro q' _ rfl; rfl
      have hcc : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (v : S.obj a),
          cast (congrArg (fun n => (S.obj n : Type)) h2)
            (cast (congrArg (fun n => (S.obj n : Type)) h1) v) =
          cast (congrArg (fun n => (S.obj n : Type)) (h1.trans h2)) v := by
        rintro a _ _ rfl rfl v; rfl
      dsimp only [u₁]
      exact congrArg (S.map (blockIn r₂ j)).toFun
        ((hcc (p₁ i).1 (r₁ i) (r₂ j) (congrFun hr₁ i) hrij (p₁ i).2.1).trans
          (hcast (p₁ i) (p₂ j) hp1j))
  unfold bwdRaw
  rw [hpb]
  have hm := prolongMk_map (prolongGamma T S) X h
    (prolongMk T (S.obj (blockLen r₁)) s₁ t
      (fun i => (S.map (blockIn r₁ i)).toFun (u₁ i)))
    (blockPaste r₂ fun j => (p₂ j).2.2)
  refine Eq.trans ?_ hm
  change prolongMk (prolongGamma T S) X (blockLen r₂)
      (prolongMk T (S.obj (blockLen r₂)) s₂ ((T.map g).toFun t) _) _ =
    prolongMk (prolongGamma T S) X (blockLen r₂)
      (prolongMk T (S.obj (blockLen r₂)) s₁ t
        (fun i => (S.map h).toFun ((S.map (blockIn r₁ i)).toFun (u₁ i)))) _
  rw [hmap, prolongMk_map T (S.obj (blockLen r₂)) g t _]

private noncomputable def bwdSmash (S T : GammaSpace) (X : PointedTop) (s : ℕ) :
    smash (T.obj s) (powSpace (prolong S X) s) → prolong (prolongGamma T S) X :=
  Quot.lift (fun p => bwdTuple S T X s p.1 p.2)
    (fun _ _ hpq =>
      Or.elim hpq (fun h => congrArg (fun p => bwdTuple S T X s p.1 p.2) h)
        (fun hb =>
          let go : ∀ p : (T.obj s) × (powSpace (prolong S X) s),
              IsBasePair (T.obj s) (powSpace (prolong S X) s) p →
              bwdTuple S T X s p.1 p.2 = (prolong (prolongGamma T S) X).pt :=
            fun p hp => Or.elim hp
              (fun h1 => Eq.trans (congrArg (fun a => bwdTuple S T X s a p.2) h1)
                (bwdTuple_pt_left S T X s p.2))
              (fun h2 => Eq.trans (congrArg (bwdTuple S T X s p.1) h2)
                (bwdTuple_pt_right S T X s p.1))
          Eq.trans (go _ hb.1) (Eq.symm (go _ hb.2))))

private noncomputable def bwdWedge (S T : GammaSpace) (X : PointedTop) :
    wedge (fun s => smash (T.obj s) (powSpace (prolong S X) s)) → prolong (prolongGamma T S) X :=
  Quot.lift (fun p => bwdSmash S T X p.1 p.2)
    (fun p q hpq =>
      Or.elim hpq (fun h => congrArg (fun z => bwdSmash S T X z.1 z.2) h)
        (fun hb =>
          Eq.trans
            (Eq.trans (congrArg (bwdSmash S T X p.1) hb.1)
              (bwdTuple_pt_left S T X p.1 (fun _ => (prolong S X).pt)))
            (Eq.symm (Eq.trans (congrArg (bwdSmash S T X q.1) hb.2)
              (bwdTuple_pt_left S T X q.1 (fun _ => (prolong S X).pt))))))

private noncomputable def bwdFun (S T : GammaSpace) (X : PointedTop) :
    prolong T (prolong S X) → prolong (prolongGamma T S) X :=
  Quot.lift (bwdWedge S T X)
    (fun _ _ huv =>
      Exists.elim huv fun _ hr => Exists.elim hr fun _ hs => Exists.elim hs fun g hg =>
        Exists.elim hg fun t ht => Exists.elim ht fun v hv =>
          Eq.trans (congrArg (bwdWedge S T X) hv.1)
            (Eq.trans (bwdTuple_map S T X g t v) (Eq.symm (congrArg (bwdWedge S T X) hv.2))))

private lemma bwd_continuous (S T : GammaSpace) (X : PointedTop) :
    Continuous (bwdFun S T X) := by
  let R := prolongGamma T S
  refine (isQuot_cont_iff (isQuotientMap_rawMk T (prolong S X))).mpr ?_
  have hsig : @Continuous (RawTriple T (prolong S X)) (prolong R X)
      (rawTripleTop T (prolong S X)) (prolong R X).top
      (bwdFun S T X ∘ rawMk T (prolong S X)) :=
    (@continuous_sigma_iff (prolong R X) ℕ
      (fun s => (T.obj s) × (Fin s → prolong S X))
      (fun s => (kProd (T.obj s) (powSpace (prolong S X) s)).top)
      (prolong R X).top (bwdFun S T X ∘ rawMk T (prolong S X))).mpr fun s => by
      haveI : @CompactlyGeneratedSpace (RawTriple S X) (rawTripleTop S X) := rawTriple_cg S X
      let tPiRaw := kPi (fun _ : Fin s => RawTriple S X) (fun _ => rawTripleTop S X)
      haveI : @CompactlyGeneratedSpace (Fin s → RawTriple S X) tPiRaw := kTop_cg _ _
      have hqPi := @isQuotientMap_kPi (RawTriple S X) (prolong S X) (rawTripleTop S X) _
        (prolong S X).top (rawMk S X) (isQuotientMap_rawMk S X) s
      have hq := @isQuotientMap_kProd_right (Fin s → RawTriple S X) (Fin s → prolong S X) (T.obj s)
        tPiRaw _ (powSpace (prolong S X) s).top (T.obj s).top
        (fun (f : Fin s → RawTriple S X) i => rawMk S X (f i)) hqPi
      refine (isQuot_cont_iff hq).mpr ?_
      let tFam : (r : Fin s → ℕ) →
          TopologicalSpace (∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) :=
        fun r => kPi (fun i => (S.obj (r i)) × (Fin (r i) → X))
          (fun i => (kProd (S.obj (r i)) (powSpace X (r i))).top)
      let hpi := @continuous_kPi_sigma_inv s ℕ (fun n => (S.obj n) × (Fin n → X))
        (fun n => (kProd (S.obj n) (powSpace X n)).top)
      have hsw_to : @Continuous
          ((T.obj s) × (Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)))
          ((Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) × (T.obj s))
          (kTop _ (@instTopologicalSpaceProd (T.obj s)
            (Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X))
            (T.obj s).top (@instTopologicalSpaceSigma _ _ tFam)))
          (kTop _ (@instTopologicalSpaceProd
            (Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X))
            (T.obj s) (@instTopologicalSpaceSigma _ _ tFam) (T.obj s).top))
          (Equiv.prodComm _ _) :=
        @kTopContinuous _ _
          (@instTopologicalSpaceProd (T.obj s)
            (Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X))
            (T.obj s).top (@instTopologicalSpaceSigma _ _ tFam))
          (@instTopologicalSpaceProd
            (Σ r : Fin s → ℕ, ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X))
            (T.obj s) (@instTopologicalSpaceSigma _ _ tFam) (T.obj s).top) _
          (@continuous_swap _ _ (T.obj s).top (@instTopologicalSpaceSigma _ _ tFam))
      have hdist := @continuous_kProd_sigma_inv (Fin s → ℕ) (T.obj s)
        (fun r => ∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) tFam (T.obj s).top
      let prep : (T.obj s) × (Fin s → RawTriple S X) →
          (Σ r : Fin s → ℕ, (∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) × (T.obj s)) :=
        fun p => ⟨fun j => (p.2 j).1, (fun j => (p.2 j).2, p.1)⟩
      have hprep := cont_comp hdist (cont_comp hsw_to
        (@kTopContinuous _ _ (@instTopologicalSpaceProd _ _ (T.obj s).top tPiRaw)
          (@instTopologicalSpaceProd _ _ (T.obj s).top (@instTopologicalSpaceSigma _ _ tFam))
          (Prod.map id _) (continuous_id.prodMap hpi)))
      let g : (Σ r : Fin s → ℕ, (∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) × (T.obj s)) →
          prolong R X :=
        fun ⟨r, ⟨px, t⟩⟩ => bwdRaw S T X s t r (fun i => (px i).1) (fun i => (px i).2)
      have hg : @Continuous _ (prolong R X)
          (@instTopologicalSpaceSigma (Fin s → ℕ) _
            (fun r => kTop _ (@instTopologicalSpaceProd _ _ (tFam r) (T.obj s).top))) _ g := by
        letI : ∀ r : Fin s → ℕ,
            TopologicalSpace ((∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) × (T.obj s)) :=
          fun r => kTop _ (@instTopologicalSpaceProd _ _ (tFam r) (T.obj s).top)
        rw [continuous_sigma_iff]
        intro r
        have hraw_R : @Continuous ((R.obj (blockLen r)) × (Fin (blockLen r) → X)) (prolong R X)
            (kProd (R.obj (blockLen r)) (powSpace X (blockLen r))).top (prolong R X).top
            (fun p => prolongMk R X (blockLen r) p.1 p.2) :=
          cont_comp (tY := rawTripleTop R X) (g := rawMk R X)
            (f := @Sigma.mk ℕ (fun n => (R.obj n) × (Fin n → X)) (blockLen r))
            (isQuot_cont (isQuotientMap_rawMk R X))
            (@continuous_sigmaMk ℕ (fun n => (R.obj n) × (Fin n → X))
              (fun n => (kProd (R.obj n) (powSpace X n)).top) (blockLen r))
        have hraw_T : @Continuous ((T.obj s) × (Fin s → S.obj (blockLen r))) (R.obj (blockLen r))
            (kProd (T.obj s) (powSpace (S.obj (blockLen r)) s)).top (R.obj (blockLen r)).top
            (fun p => prolongMk T (S.obj (blockLen r)) s p.1 p.2) :=
          cont_comp (tY := rawTripleTop T (S.obj (blockLen r))) (g := rawMk T (S.obj (blockLen r)))
            (f := @Sigma.mk ℕ (fun n => (T.obj n) × (Fin n → S.obj (blockLen r))) s)
            (isQuot_cont (isQuotientMap_rawMk T (S.obj (blockLen r))))
            (@continuous_sigmaMk ℕ (fun n => (T.obj n) × (Fin n → S.obj (blockLen r)))
              (fun n => (kProd (T.obj n) (powSpace (S.obj (blockLen r)) n)).top) s)
        refine cont_comp
          (tX := kTop _ (@instTopologicalSpaceProd _ _ (tFam r) (T.obj s).top))
          (tY := (kProd (R.obj (blockLen r)) (powSpace X (blockLen r))).top)
          (tZ := (prolong R X).top)
          (f := fun a =>
            (prolongMk T (S.obj (blockLen r)) s a.2
              (fun i => (S.map (blockIn r i)).toFun (a.1 i).1),
              blockPaste r (fun i => (a.1 i).2)))
          (g := fun p => prolongMk R X (blockLen r) p.1 p.2) hraw_R ?_
        refine @continuous_from_compactlyGenerated.{0} _ _
          (@instTopologicalSpaceProd _ _ (tFam r) (T.obj s).top)
          (kProd (R.obj (blockLen r)) (powSpace X (blockLen r))).top _ fun K γ => ?_
        refine (@continuous_from_compHaus_kTop_iff K ((R.obj (blockLen r)) × (Fin (blockLen r) → X))
          _ _ _ (@instTopologicalSpaceProd _ _ (R.obj (blockLen r)).top
            (powSpace X (blockLen r)).top) _).mpr ?_
        have hpx : @Continuous K (∀ i : Fin s, (S.obj (r i)) × (Fin (r i) → X)) _
            (@Pi.topologicalSpace _ _ (fun i => (kProd (S.obj (r i)) (powSpace X (r i))).top))
            (fun k => (γ k).1) :=
          cont_le_rng (kTop_le _ _)
            (cont_comp (@continuous_fst _ _ (tFam r) (T.obj s).top) (cmap_cont γ))
        have ht : @Continuous K (T.obj s) _ (T.obj s).top (fun k => (γ k).2) :=
          cont_comp (@continuous_snd _ _ (tFam r) (T.obj s).top) (cmap_cont γ)
        have hu : ∀ i : Fin s, @Continuous K (S.obj (r i)) _ (S.obj (r i)).top
            (fun k => ((γ k).1 i).1) := fun i =>
          cont_comp (@continuous_fst _ _ (S.obj (r i)).top (powSpace X (r i)).top)
            (cont_le_rng (kTop_le _ _)
              (cont_comp (@continuous_apply (Fin s) (fun j => (S.obj (r j)) × (Fin (r j) → X))
                (fun j => (kProd (S.obj (r j)) (powSpace X (r j))).top) i) hpx))
        have hx : ∀ i : Fin s, @Continuous K (Fin (r i) → X) _
            (@Pi.topologicalSpace _ _ fun _ => X.top) (fun k => ((γ k).1 i).2) := fun i =>
          cont_le_rng (kTop_le _ _)
            (cont_comp (@continuous_snd _ _ (S.obj (r i)).top (powSpace X (r i)).top)
              (cont_le_rng (kTop_le _ _)
                (cont_comp (@continuous_apply (Fin s) (fun j => (S.obj (r j)) × (Fin (r j) → X))
                  (fun j => (kProd (S.obj (r j)) (powSpace X (r j))).top) i) hpx)))
        have hvec1 : @Continuous K (Fin s → S.obj (blockLen r)) _
            (powSpace (S.obj (blockLen r)) s).top
            (fun k i => (S.map (blockIn r i)).toFun ((γ k).1 i).1) :=
          (@continuous_from_compHaus_kTop_iff K (Fin s → S.obj (blockLen r)) _ _ _
            (@Pi.topologicalSpace _ _ fun _ => (S.obj (blockLen r)).top) _).mpr <|
            (@continuous_pi_iff K (Fin s) (fun _ => S.obj (blockLen r)) inferInstance
              (fun _ => (S.obj (blockLen r)).top) _).mpr fun i =>
              cont_comp (S.map (blockIn r i)).continuous_toFun (hu i)
        have h1 : @Continuous K (R.obj (blockLen r)) _ (R.obj (blockLen r)).top
            (fun k => prolongMk T (S.obj (blockLen r)) s (γ k).2
              (fun i => (S.map (blockIn r i)).toFun ((γ k).1 i).1)) :=
          cont_comp
            (tX := inferInstance)
            (tY := (kProd (T.obj s) (powSpace (S.obj (blockLen r)) s)).top)
            (tZ := (R.obj (blockLen r)).top)
            (g := fun p : (T.obj s) × (Fin s → S.obj (blockLen r)) =>
              prolongMk T (S.obj (blockLen r)) s p.1 p.2)
            hraw_T ((@continuous_from_compHaus_kTop_iff K
            ((T.obj s) × (Fin s → S.obj (blockLen r))) _ _ _
            (@instTopologicalSpaceProd _ _ (T.obj s).top (powSpace (S.obj (blockLen r)) s).top)
            _).mpr (cont_prodMk ht hvec1))
        have h2 : @Continuous K (Fin (blockLen r) → X) _ (powSpace X (blockLen r)).top
            (fun k => blockPaste r (fun i => ((γ k).1 i).2)) :=
          (@continuous_from_compHaus_kTop_iff K (Fin (blockLen r) → X) _ _ _
            (@Pi.topologicalSpace _ _ fun _ => X.top) _).mpr <|
            (@continuous_pi_iff K (Fin (blockLen r)) (fun _ => X) inferInstance
              (fun _ => X.top) _).mpr fun m =>
              cont_comp
                (@continuous_apply (Fin (r ((blockEquiv r).symm m).1)) (fun _ => X) (fun _ => X.top)
                  ((blockEquiv r).symm m).2) (hx ((blockEquiv r).symm m).1)
        exact cont_prodMk h1 h2
      have hfeq : ((fun a => (bwdFun S T X ∘ rawMk T (prolong S X)) ⟨s, a⟩) ∘
          Prod.map id (fun f i => rawMk S X (f i))) = g ∘ prep := by
        funext ⟨t, p⟩
        exact bwdTuple_mk S T X s t p
      exact Eq.mp (congrArg
        (fun f => @Continuous _ _
          (kTop ((T.obj s) × (Fin s → RawTriple S X))
            (@instTopologicalSpaceProd _ _ (T.obj s).top tPiRaw))
          (prolong R X).top f) hfeq.symm)
        (cont_comp hg hprep)
  exact hsig

/-! ### Part 6: Mutual inverses, naturality, and conclusion -/

private lemma fwd_bwd (S T : GammaSpace) (X : PointedTop) (z : prolong T (prolong S X)) :
    fwdFun S T X (bwdFun S T X z) = z := by
  refine prolong_ind (fun z => fwdFun S T X (bwdFun S T X z) = z) (fun s t v => ?_) z
  choose p hp using fun i : Fin s => rawMk_surjective S X (v i)
  have hv : v = fun i => rawMk S X (p i) := funext fun i => (hp i).symm
  rw [hv]
  change fwdFun S T X (bwdTuple S T X s t (fun i => rawMk S X (p i))) = _
  rw [bwdTuple_mk, bwdRaw, fwdFun_mk]
  congr 1
  funext i
  rw [prolongMk_map, powPullback_blockIn]
  rfl

private lemma bwd_fwd (S T : GammaSpace) (X : PointedTop) (z : prolong (prolongGamma T S) X) :
    bwdFun S T X (fwdFun S T X z) = z := by
  refine prolong_ind (fun z => bwdFun S T X (fwdFun S T X z) = z) (fun r q x => ?_) z
  refine prolong_ind (fun q => bwdFun S T X (fwdFun S T X (prolongMk (prolongGamma T S) X r q x)) =
      prolongMk (prolongGamma T S) X r q x) (fun s t u => ?_) q
  change bwdTuple S T X s t (fun i => rawMk S X ⟨r, (u i, x)⟩) = _
  rw [bwdTuple_mk]
  unfold bwdRaw
  let rC : Fin s → ℕ := fun _ => r
  let fld := blockFold s r
  have hpb : blockPaste rC (fun _ => x) = powPullback X fld x := by
    funext m; rfl
  have hmap : ∀ i : Fin s,
      (S.map fld).toFun ((S.map (blockIn rC i)).toFun (u i)) = u i := by
    intro i
    rw [← S.map_comp]
    have hc : fld.comp (blockIn rC i) = GammaHom.id r := by
      apply gammaHom_ext; intro o
      cases o <;> simp [GammaHom.comp, GammaHom.id, fld, blockFold, blockIn, rC]
    rw [hc, S.map_id]
  rw [hpb]
  have hm := (prolongMk_map (prolongGamma T S) X fld
    (prolongMk T (S.obj (blockLen rC)) s t (fun i => (S.map (blockIn rC i)).toFun (u i))) x).symm
  refine hm.trans ?_
  change prolongMk (prolongGamma T S) X r
    (prolongMk T (S.obj r) s t
      (fun i => (S.map fld).toFun ((S.map (blockIn rC i)).toFun (u i)))) x =
    _
  simp_rw [hmap]

private lemma fwd_natural (S T : GammaSpace) {X Y : PointedTop} (h : PointedContMap X Y)
    (z : prolong (prolongGamma T S) X) :
    fwdFun S T Y (prolongMapFun (prolongGamma T S) h.toFun h.map_pt z) =
      prolongMapFun T (prolongMapFun S h.toFun h.map_pt) (prolongMapPt S h.toFun h.map_pt)
        (fwdFun S T X z) := by
  refine prolong_ind
    (fun z => fwdFun S T Y (prolongMapFun (prolongGamma T S) h.toFun h.map_pt z) =
      prolongMapFun T (prolongMapFun S h.toFun h.map_pt) (prolongMapPt S h.toFun h.map_pt)
        (fwdFun S T X z))
    (fun r q x => ?_) z
  refine prolong_ind
    (fun q => fwdFun S T Y
      (prolongMapFun (prolongGamma T S) h.toFun h.map_pt (prolongMk (prolongGamma T S) X r q x)) =
      prolongMapFun T (prolongMapFun S h.toFun h.map_pt) (prolongMapPt S h.toFun h.map_pt)
        (fwdFun S T X (prolongMk (prolongGamma T S) X r q x)))
    (fun s t u => rfl) q

private noncomputable def prolongCompHomeo (S T : GammaSpace) (X : PointedTop) :
    PointedHomeo (prolong (prolongGamma T S) X) (prolong T (prolong S X)) where
  toHomeomorph :=
    { toFun := fwdFun S T X
      invFun := bwdFun S T X
      left_inv := bwd_fwd S T X
      right_inv := fwd_bwd S T X
      continuous_toFun := fwd_continuous S T X
      continuous_invFun := bwd_continuous S T X }
  map_pt := by
    change prolongMk T (prolong S X) 0 (T.obj 0).pt
      (fun i => prolongMk S X 0 (Fin.elim0 i) Fin.elim0) = (prolong T (prolong S X)).pt
    exact Eq.trans
      (congrArg (prolongMk T (prolong S X) 0 (T.obj 0).pt) (funext fun i => Fin.elim0 i))
      (prolongMk_pt_right T (prolong S X) 0 (T.obj 0).pt)

end MO343781Proof

theorem OMA.solution : type_of% @OMA.S_mo_343781.main :=
  fun S T => ⟨MO343781Proof.prolongCompHomeo S T, fun h z => MO343781Proof.fwd_natural S T h z⟩
