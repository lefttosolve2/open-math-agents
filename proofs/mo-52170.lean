import OMAStatements.S_mo_52170

/-!
# Solution to mo-52170

We prove that in the category of weak Hausdorff compactly generated spaces (`CGWH`), Milnor's
strong topology on the join is not needed for the orbit map `E_n G → B_n G` to be a locally
trivial principal `G`-bundle. For every group object `G` in `CGWH` (in particular, every weak
Hausdorff compactly generated topological group) and every `n : ℕ`, with `E_n G` constructed by
`n`-fold repeated categorical pushout join of `G` with itself along
`X ×_k CY ← X ×_k Y → CX ×_k Y`, we establish:

1. **Cartesian-closed quotient preservation in `CG`**: For compactly generated spaces `X, Z` and
   any quotient map `q : X → Y`, the map `q ×_k id_Z : X ×_k Z → Y ×_k Z` is a quotient map
   (proved directly via the compact-Hausdorff test-open topology on `C(Z, W)` and the tube lemma),
   and every open subspace of a compactly generated space is compactly generated in its subspace
   topology.
2. **McCord diagonal and quotient criteria in `CGWH`**: A compactly generated space `X` is weak
   Hausdorff iff its diagonal is closed in `X ×_k X`; consequently `CGWH` is closed under `×_k`
   and under quotients whose kernel pair is closed in `W ×_k W`.
3. **Pushout join identification**: For `E, G` in `CGWH`, `PushoutJoin E G` is `G`-equivariantly
   homeomorphic to the quotient `(E ×_k G ×_k I) / ~` collapsing `E` at `t = 0` and `G` at
   `t = 1`, hence lies in `CGWH` and carries a continuous diagonal right action
   `(E *_k G) ×_k G → E *_k G`.
4. **Inductive equivariant coordinate covers and local triviality**: By induction on `n`, `E_n G`
   lies in `CGWH`, has continuous diagonal right action `E_n G ×_k G → E_n G`, and admits a
   covering family of continuous `G`-invariant coordinates `τ : E_n G → I` paired with continuous
   right `G`-equivariant projections `π : {x | 0 < τ x} → G` (built using restriction of quotient
   maps to open preimages). From this we deduce freeness of the action, closedness of the orbit
   relation in `E_n G ×_k E_n G` (hence `B_n G ∈ CGWH`), continuous local sections `σ : U → V`,
   and right `G`-equivariant local trivializations `p_n ⁻¹' U ≃ₜ U ×_k G` over `U`.
-/

namespace Mo52170Proof

open TopologicalSpace Filter Topology Set
open OMA.S_mo_52170

universe u

/-! ### Section 1: Categorical products, open subspaces, and quotient preservation in `CG` -/

private theorem cgProd_ext {X Y : Type u} {p q : CGProd X Y}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

private theorem compactlyGenerated_le_orig (W : Type u) [tW : TopologicalSpace W] :
    TopologicalSpace.compactlyGenerated.{u} W ≤ tW := by
  rw [← continuous_id_iff_le]
  exact continuous_coinduced_dom.2 (continuous_sigma_iff.2 fun i => i.2.continuous)

private theorem continuous_into_compactlyGenerated {K W : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [tW : TopologicalSpace W]
    {f : K → W} (hf : Continuous f) :
    @Continuous K W _ (TopologicalSpace.compactlyGenerated.{u} W) f := by
  let idx : (S : CompHaus.{u}) × C(S, W) := ⟨CompHaus.of K, ⟨f, hf⟩⟩
  refine @continuous_def K W _ (TopologicalSpace.compactlyGenerated.{u} W) f |>.2 fun s hs => ?_
  exact (isOpen_sigma_iff.1 (isOpen_coinduced.1 hs)) idx

private theorem continuous_cgProd_toProd {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (CGProd.toProd : CGProd X Y → X × Y) := by
  rw [continuous_iff_le_induced]
  exact induced_mono (compactlyGenerated_le_orig (X × Y))

private theorem continuous_cgProd_fst {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (CGProd.fst : CGProd X Y → X) :=
  continuous_fst.comp continuous_cgProd_toProd

private theorem continuous_cgProd_snd {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (CGProd.snd : CGProd X Y → Y) :=
  continuous_snd.comp continuous_cgProd_toProd

private theorem continuous_cgProd_mk_of_compHaus {K X Y : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : K → X} {g : K → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a : K => (⟨f a, g a⟩ : CGProd X Y)) := by
  rw [continuous_induced_rng]
  exact continuous_into_compactlyGenerated (hf.prodMk hg)

private theorem cg_cgProd (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    CompactlyGeneratedSpace (CGProd X Y) := by
  refine compactlyGeneratedSpace_of_isOpen fun s hs => ?_
  refine ⟨{p : X × Y | (⟨p.1, p.2⟩ : CGProd X Y) ∈ s}, ?_, ?_⟩
  · rw [isOpen_coinduced, isOpen_sigma_iff]
    rintro ⟨S, g⟩
    have hfg : Continuous (fun a : S => (⟨(g a).1, (g a).2⟩ : CGProd X Y)) :=
      continuous_cgProd_mk_of_compHaus (continuous_fst.comp g.continuous)
        (continuous_snd.comp g.continuous)
    exact hs S _ hfg
  · ext p; cases p; rfl

private theorem continuous_cgProd_mk {Z X Y : Type u}
    [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : Z → X} {g : Z → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : Z => (⟨f z, g z⟩ : CGProd X Y)) :=
  continuous_from_compactlyGeneratedSpace _ fun _ _ _ _ _ he =>
    continuous_cgProd_mk_of_compHaus (hf.comp he) (hg.comp he)

private theorem continuous_cgProd_map {X Y X' Y' : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : X → X'} {g : Y → Y'} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : CGProd X Y => (⟨f p.fst, g p.snd⟩ : CGProd X' Y')) := by
  have : CompactlyGeneratedSpace (CGProd X Y) := cg_cgProd X Y
  exact continuous_cgProd_mk (hf.comp continuous_cgProd_fst) (hg.comp continuous_cgProd_snd)

private def cgProdComm (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    CGProd X Y ≃ₜ CGProd Y X where
  toFun p := ⟨p.snd, p.fst⟩
  invFun q := ⟨q.snd, q.fst⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl
  continuous_toFun := by
    have := cg_cgProd X Y
    exact continuous_cgProd_mk continuous_cgProd_snd continuous_cgProd_fst
  continuous_invFun := by
    have := cg_cgProd Y X
    exact continuous_cgProd_mk continuous_cgProd_snd continuous_cgProd_fst

private theorem cg_of_compHaus (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    CompactlyGeneratedSpace K :=
  compactlyGeneratedSpace_of_isOpen fun _ hs => hs K id continuous_id

private theorem cg_of_isQuotientMap {X Y : Type u} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] [CompactlyGeneratedSpace X] {q : X → Y}
    (hq : Topology.IsQuotientMap q) : CompactlyGeneratedSpace Y :=
  compactlyGeneratedSpace_of_coinduced hq.continuous hq.eq_coinduced

private theorem cg_of_isOpen {X : Type u} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    {U : Set X} (hU : IsOpen U) : CompactlyGeneratedSpace U := by
  refine compactlyGeneratedSpace_of_isOpen fun s hs => ?_
  have hopenX : IsOpen ((Subtype.val : U → X) '' s) := by
    refine CompactlyGeneratedSpace.isOpen' fun K _ _ _ f hf => ?_
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    rcases ht₀ with ⟨u₀, hu₀s, hfu₀⟩
    have ht₀U : t₀ ∈ f ⁻¹' U := by
      change f t₀ ∈ U
      rw [← hfu₀]
      exact u₀.2
    obtain ⟨B, hB_nhds, hB_closed, hB_sub⟩ :=
      exists_mem_nhds_isClosed_subset ((hU.preimage hf).mem_nhds ht₀U)
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB_closed.isCompact
    let g : B → U := fun b => ⟨f b.1, hB_sub b.2⟩
    have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk fun b => hB_sub b.2
    have hgs : IsOpen (g ⁻¹' s) := hs B g hg
    rcases isOpen_induced_iff.1 hgs with ⟨W, hWo, hWeq⟩
    refine ⟨interior B ∩ W, ?_, isOpen_interior.inter hWo, ?_⟩
    · intro t ht
      have htB : t ∈ B := interior_subset ht.1
      have htb : (⟨t, htB⟩ : B) ∈ g ⁻¹' s := by
        rw [← hWeq]; exact ht.2
      exact ⟨g ⟨t, htB⟩, htb, rfl⟩
    · have ht₀_int : t₀ ∈ interior B := mem_interior_iff_mem_nhds.2 hB_nhds
      have ht₀B : t₀ ∈ B := interior_subset ht₀_int
      have hgt₀ : g ⟨t₀, ht₀B⟩ = u₀ := Subtype.ext hfu₀.symm
      have hmem : (⟨t₀, ht₀B⟩ : B) ∈ g ⁻¹' s := by
        change g ⟨t₀, ht₀B⟩ ∈ s; rwa [hgt₀]
      rw [← hWeq] at hmem
      exact ⟨ht₀_int, hmem⟩
  have hpre : (Subtype.val : U → X) ⁻¹' ((Subtype.val : U → X) '' s) = s :=
    Set.preimage_image_eq s Subtype.val_injective
  rw [← hpre]
  exact hopenX.preimage continuous_subtype_val

/-- Wrapper for `C(Z, W)` equipped with the compact-Hausdorff test-open topology, used to prove
that `(-) ×_k Z` preserves quotient maps for every compactly generated space `Z`. -/
private structure TestMap (Z W : Type u) [TopologicalSpace Z] [TopologicalSpace W] where
  fn : C(Z, W)

private instance instTopTestMap (Z W : Type u) [TopologicalSpace Z] [TopologicalSpace W] :
    TopologicalSpace (TestMap Z W) :=
  TopologicalSpace.generateFrom
    {M : Set (TestMap Z W) |
      ∃ (K : Type u) (tK : TopologicalSpace K),
        @CompactSpace K tK ∧ @T2Space K tK ∧
          ∃ (k : K → Z) (U : Set W),
            @Continuous K Z tK _ k ∧ IsOpen U ∧
              M = {φ : TestMap Z W | ∀ a : K, φ.fn (k a) ∈ U}}

private theorem continuous_testOpen_eval {Z W : Type u}
    [TopologicalSpace Z] [TopologicalSpace W] :
    Continuous (fun p : CGProd (TestMap Z W) Z => p.fst.fn p.snd) := by
  have : CompactlyGeneratedSpace (CGProd (TestMap Z W) Z) := cg_cgProd (TestMap Z W) Z
  refine continuous_from_compactlyGeneratedSpace _ fun L _ _ _ g hg => ?_
  have hF : Continuous (fun l : L => (g l).fst) := continuous_cgProd_fst.comp hg
  have hh : Continuous (fun l : L => (g l).snd) := continuous_cgProd_snd.comp hg
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro l₀ hl₀
  have hpre_open : IsOpen ((fun l : L => (g l₀).fst.fn (g l).snd) ⁻¹' U) :=
    hU.preimage (((g l₀).fst.fn.continuous).comp hh)
  obtain ⟨B, hB_nhds, hB_closed, hB_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hpre_open.mem_nhds hl₀)
  have hB_comp : CompactSpace B := isCompact_iff_compactSpace.1 hB_closed.isCompact
  let k : B → Z := fun b => (g b.1).snd
  have hk : Continuous k := hh.comp continuous_subtype_val
  let M : Set (TestMap Z W) := {φ : TestMap Z W | ∀ b : B, φ.fn (k b) ∈ U}
  have hMo : IsOpen M :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨B, inferInstance, hB_comp, inferInstance, k, U, hk, hU, rfl⟩
  refine ⟨interior B ∩ (fun l : L => (g l).fst) ⁻¹' M, ?_,
    isOpen_interior.inter (hMo.preimage hF), ?_⟩
  · intro l hl
    exact hl.2 ⟨l, interior_subset hl.1⟩
  · exact ⟨mem_interior_iff_mem_nhds.2 hB_nhds, fun b => hB_sub b.2⟩

private theorem continuous_testOpen_curry {X Z W : Type u}
    [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    [TopologicalSpace W] {ψ : CGProd X Z → W} (hψ : Continuous ψ) :
    Continuous (fun x : X =>
      (⟨⟨fun z : Z => ψ ⟨x, z⟩,
        hψ.comp (continuous_cgProd_mk continuous_const continuous_id)⟩⟩ : TestMap Z W)) := by
  refine continuous_from_compactlyGeneratedSpace _ fun L _ _ _ e he => ?_
  refine continuous_generateFrom_iff.2 ?_
  rintro M ⟨K, tK, hKc, hKt2, k, U, hk, hU, rfl⟩
  let _ : TopologicalSpace K := tK
  have : CompactSpace K := hKc
  have : T2Space K := hKt2
  have hek : Continuous (fun lk : L × K => (⟨e lk.1, k lk.2⟩ : CGProd X Z)) :=
    continuous_cgProd_mk_of_compHaus (he.comp continuous_fst) (hk.comp continuous_snd)
  have hΩ : IsOpen ((fun lk : L × K => ψ ⟨e lk.1, k lk.2⟩) ⁻¹' U) := hU.preimage (hψ.comp hek)
  rw [isOpen_iff_forall_mem_open]
  intro l₀ hl₀
  have hslice : ({l₀} : Set L) ×ˢ (Set.univ : Set K) ⊆
      (fun lk : L × K => ψ ⟨e lk.1, k lk.2⟩) ⁻¹' U := by
    rintro ⟨l, a⟩ ⟨hl, _⟩
    rcases Set.mem_singleton_iff.1 hl with rfl
    exact hl₀ a
  obtain ⟨V, V', hVo, _, hl₀V, hunivV', hVV'⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hΩ hslice
  refine ⟨V, fun l hl a => hVV' (Set.mk_mem_prod hl (hunivV' (Set.mem_univ a))), hVo,
    hl₀V (Set.mem_singleton l₀)⟩

private structure CoindWrap {A : Type u} [TopologicalSpace A] {B : Type u} (f : A → B) where
  val : B

private instance instTopCoindWrap {A : Type u} [tA : TopologicalSpace A] {B : Type u}
    (f : A → B) : TopologicalSpace (CoindWrap f) :=
  TopologicalSpace.coinduced (fun a : A => (⟨f a⟩ : CoindWrap f)) tA

private theorem isQuotientMap_cgProd_left {X Y Z : Type u}
    [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    {q : X → Y} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (fun p : CGProd X Z => (⟨q p.fst, p.snd⟩ : CGProd Y Z)) := by
  let F : CGProd X Z → CGProd Y Z := fun p => ⟨q p.fst, p.snd⟩
  have hF_cont : Continuous F := continuous_cgProd_map hq.continuous continuous_id
  have hF_surj : Function.Surjective F := by
    intro r
    obtain ⟨x, hx⟩ := hq.surjective r.fst
    exact ⟨⟨x, r.snd⟩, cgProd_ext hx rfl⟩
  refine ⟨⟨le_antisymm ?_ (continuous_iff_coinduced_le.1 hF_cont)⟩, hF_surj⟩
  let W : Type u := CoindWrap F
  have hψ : Continuous (fun p : CGProd X Z => (⟨F p⟩ : W)) := continuous_coinduced_rng
  have hslice : ∀ y : Y, Continuous (fun z : Z => (⟨⟨y, z⟩⟩ : W)) := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact hψ.comp (continuous_cgProd_mk continuous_const continuous_id)
  let gHat : Y → TestMap Z W := fun y => ⟨⟨fun z => ⟨⟨y, z⟩⟩, hslice y⟩⟩
  have hgHat_comp : Continuous (gHat ∘ q) := by
    have hc := continuous_testOpen_curry (W := W) hψ
    have heq : (fun x : X =>
        (⟨⟨fun z : Z => (⟨F ⟨x, z⟩⟩ : W),
          hψ.comp (continuous_cgProd_mk continuous_const continuous_id)⟩⟩ : TestMap Z W)) =
        gHat ∘ q := by
      funext x; rfl
    rwa [heq] at hc
  have hgHat : Continuous gHat := hq.continuous_iff.2 hgHat_comp
  have hev : Continuous (fun p : CGProd (TestMap Z W) Z => p.fst.fn p.snd) :=
    continuous_testOpen_eval (Z := Z) (W := W)
  have hwrap : Continuous (fun r : CGProd Y Z => (⟨r⟩ : W)) :=
    hev.comp (continuous_cgProd_map hgHat continuous_id)
  intro s hs
  exact hwrap.isOpen_preimage {w : W | w.val ∈ s} hs

private theorem isQuotientMap_cgProd_right {X Y Z : Type u}
    [TopologicalSpace X] [CompactlyGeneratedSpace X]
    [TopologicalSpace Y] [CompactlyGeneratedSpace Y]
    [TopologicalSpace Z]
    {q : Y → Z} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (fun p : CGProd X Y => (⟨p.fst, q p.snd⟩ : CGProd X Z)) := by
  have h1 : Topology.IsQuotientMap (fun p : CGProd Y X => (⟨q p.fst, p.snd⟩ : CGProd Z X)) :=
    isQuotientMap_cgProd_left hq
  have h2 : Topology.IsQuotientMap
      ((cgProdComm Z X) ∘ (fun p : CGProd Y X => (⟨q p.fst, p.snd⟩ : CGProd Z X)) ∘
        (cgProdComm X Y)) :=
    (cgProdComm Z X).isQuotientMap.comp (h1.comp (cgProdComm X Y).isQuotientMap)
  exact h2

private theorem isQuotientMap_restrict_open {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : Topology.IsQuotientMap q) {U : Set Y} (hU : IsOpen U) :
    Topology.IsQuotientMap (fun x : q ⁻¹' U => (⟨q x.1, x.2⟩ : U)) := by
  let qU : q ⁻¹' U → U := fun x => ⟨q x.1, x.2⟩
  have hqUc : Continuous qU :=
    (hq.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2
  refine ⟨⟨le_antisymm (fun s hs => ?_) (continuous_iff_coinduced_le.1 hqUc)⟩, fun u => ?_⟩
  · have hopen_pre : IsOpen ((Subtype.val : q ⁻¹' U → X) '' (qU ⁻¹' s)) :=
      (hU.preimage hq.continuous).isOpenMap_subtype_val _ hs
    have heq : (Subtype.val : q ⁻¹' U → X) '' (qU ⁻¹' s) =
        q ⁻¹' ((Subtype.val : U → Y) '' s) := by
      ext x
      constructor
      · rintro ⟨⟨x', hx'U⟩, hxs, rfl⟩
        exact ⟨⟨q x', hx'U⟩, hxs, rfl⟩
      · rintro ⟨⟨y, hyU⟩, hys, hqx⟩
        have hyx : q x = y := hqx.symm
        have hxU : x ∈ q ⁻¹' U := by change q x ∈ U; rwa [hyx]
        refine ⟨⟨x, hxU⟩, ?_, rfl⟩
        change (⟨q x, hxU⟩ : U) ∈ s
        have : (⟨q x, hxU⟩ : U) = ⟨y, hyU⟩ := Subtype.ext hyx
        rwa [this]
    rw [heq] at hopen_pre
    have hopenY : IsOpen ((Subtype.val : U → Y) '' s) := hq.isOpen_preimage.1 hopen_pre
    have hpre : (Subtype.val : U → Y) ⁻¹' ((Subtype.val : U → Y) '' s) = s :=
      Set.preimage_image_eq s Subtype.val_injective
    rw [← hpre]
    exact hopenY.preimage continuous_subtype_val
  · obtain ⟨x, hx⟩ := hq.surjective u.1
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change q x ∈ U; rw [hx]; exact u.2

/-! ### Section 2: Weak Hausdorff spaces, McCord's diagonal lemma, and quotients in `CGWH` -/

private theorem isClosed_singleton_of_weakHausdorff {X : Type u} [TopologicalSpace X]
    (hX : WeakHausdorffSpace X) (x : X) : IsClosed ({x} : Set X) := by
  have h := hX (ULift.{u} PUnit) inferInstance inferInstance (fun _ => x) continuous_const
  have hr : Set.range (fun _ : ULift.{u} PUnit => x) = {x} := by
    ext y; simp
  rwa [hr] at h

private theorem isClosed_eq_of_weakHausdorff {X K : Type u}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hX : WeakHausdorffSpace X) {f g : K → X} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {t : K | f t = g t} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t₀ ht₀
  have hne : g t₀ ≠ f t₀ := fun e => ht₀ e.symm
  have hcl_pt : IsClosed (g ⁻¹' ({f t₀} : Set X)) :=
    (isClosed_singleton_of_weakHausdorff hX (f t₀)).preimage hg
  have hmem_compl : t₀ ∈ (g ⁻¹' ({f t₀} : Set X))ᶜ := hne
  obtain ⟨B, hB_nhds, hB_closed, hB_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hcl_pt.isOpen_compl.mem_nhds hmem_compl)
  have hB_comp : CompactSpace B := isCompact_iff_compactSpace.1 hB_closed.isCompact
  have hcl_img : IsClosed (Set.range (fun b : B => g b.1)) :=
    hX B hB_comp inferInstance (fun b : B => g b.1) (hg.comp continuous_subtype_val)
  have hnot_img : f t₀ ∉ Set.range (fun b : B => g b.1) := by
    rintro ⟨b, hb⟩
    exact hB_sub b.2 hb
  refine ⟨interior B ∩ (f ⁻¹' Set.range (fun b : B => g b.1))ᶜ, ?_,
    isOpen_interior.inter (hcl_img.preimage hf).isOpen_compl,
    mem_interior_iff_mem_nhds.2 hB_nhds, hnot_img⟩
  intro t ht heq
  apply ht.2
  change f t ∈ Set.range (fun b : B => g b.1)
  rw [heq]
  exact ⟨⟨t, interior_subset ht.1⟩, rfl⟩

private theorem isClosed_eq_cg_of_weakHausdorff {X Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Z] [CompactlyGeneratedSpace Z]
    (hX : WeakHausdorffSpace X) {f g : Z → X} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z : Z | f z = g z} :=
  CompactlyGeneratedSpace.isClosed' fun _ _ _ _ _ he =>
    isClosed_eq_of_weakHausdorff hX (hf.comp he) (hg.comp he)

private theorem isClosed_diag_of_weakHausdorff {X : Type u} [TopologicalSpace X]
    (hX : WeakHausdorffSpace X) :
    IsClosed {p : CGProd X X | p.fst = p.snd} := by
  have := cg_cgProd X X
  exact isClosed_eq_cg_of_weakHausdorff hX continuous_cgProd_fst continuous_cgProd_snd

private theorem weakHausdorff_of_isClosed_diag {X : Type u}
    [TopologicalSpace X] [CompactlyGeneratedSpace X]
    (hdiag : IsClosed {p : CGProd X X | p.fst = p.snd}) :
    WeakHausdorffSpace X := by
  intro K _ hKc hKt2 f hf
  have := hKc; have := hKt2
  refine CompactlyGeneratedSpace.isClosed' fun L _ _ _ g hg => ?_
  have hgf : Continuous (fun lk : L × K => (⟨g lk.1, f lk.2⟩ : CGProd X X)) :=
    continuous_cgProd_mk_of_compHaus (hg.comp continuous_fst) (hf.comp continuous_snd)
  have hC : IsClosed {lk : L × K | g lk.1 = f lk.2} := hdiag.preimage hgf
  have hproj : Prod.fst '' {lk : L × K | g lk.1 = f lk.2} = g ⁻¹' Set.range f := by
    ext l
    constructor
    · rintro ⟨⟨l', k⟩, hlk, rfl⟩; exact ⟨k, hlk.symm⟩
    · rintro ⟨k, hk⟩; exact ⟨(l, k), hk.symm, rfl⟩
  rw [← hproj]
  exact (hC.isCompact.image continuous_fst).isClosed

private theorem weakHausdorff_of_t2 (X : Type u) [TopologicalSpace X] [T2Space X] :
    WeakHausdorffSpace X := by
  intro K _ hKc _ f hf
  have := hKc
  exact (isCompact_range hf).isClosed

private theorem isCGWH_cgProd {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCGWH X) (hY : IsCGWH Y) : IsCGWH (CGProd X Y) := by
  have : CompactlyGeneratedSpace (CGProd X Y) := cg_cgProd X Y
  refine ⟨inferInstance, weakHausdorff_of_isClosed_diag ?_⟩
  have := cg_cgProd (CGProd X Y) (CGProd X Y)
  have h1 : IsClosed {q : CGProd (CGProd X Y) (CGProd X Y) | q.fst.fst = q.snd.fst} :=
    isClosed_eq_cg_of_weakHausdorff hX.2
      (continuous_cgProd_fst.comp continuous_cgProd_fst)
      (continuous_cgProd_fst.comp continuous_cgProd_snd)
  have h2 : IsClosed {q : CGProd (CGProd X Y) (CGProd X Y) | q.fst.snd = q.snd.snd} :=
    isClosed_eq_cg_of_weakHausdorff hY.2
      (continuous_cgProd_snd.comp continuous_cgProd_fst)
      (continuous_cgProd_snd.comp continuous_cgProd_snd)
  have heq : {q : CGProd (CGProd X Y) (CGProd X Y) | q.fst = q.snd} =
      {q | q.fst.fst = q.snd.fst} ∩ {q | q.fst.snd = q.snd.snd} := by
    ext q
    exact ⟨fun h => ⟨congrArg CGProd.fst h, congrArg CGProd.snd h⟩,
      fun ⟨a, b⟩ => cgProd_ext a b⟩
  rw [heq]
  exact h1.inter h2

private theorem isCGWH_of_isQuotientMap {W Z : Type u}
    [TopologicalSpace W] [CompactlyGeneratedSpace W] [TopologicalSpace Z]
    {q : W → Z} (hq : Topology.IsQuotientMap q)
    (hrel : IsClosed {p : CGProd W W | q p.fst = q p.snd}) :
    IsCGWH Z := by
  have : CompactlyGeneratedSpace Z := cg_of_isQuotientMap hq
  refine ⟨inferInstance, weakHausdorff_of_isClosed_diag ?_⟩
  have hq1 : Topology.IsQuotientMap (fun p : CGProd W W => (⟨q p.fst, p.snd⟩ : CGProd Z W)) :=
    isQuotientMap_cgProd_left hq
  have hq2 : Topology.IsQuotientMap (fun p : CGProd Z W => (⟨p.fst, q p.snd⟩ : CGProd Z Z)) :=
    isQuotientMap_cgProd_right hq
  have hqq : Topology.IsQuotientMap (fun p : CGProd W W => (⟨q p.fst, q p.snd⟩ : CGProd Z Z)) :=
    hq2.comp hq1
  exact hqq.isClosed_preimage.1 hrel

private theorem isCGWH_uliftI : IsCGWH (ULift.{u} unitInterval) := by
  have : CompactlyGeneratedSpace (ULift.{u} unitInterval) :=
    cg_of_compHaus (ULift.{u} unitInterval)
  exact ⟨inferInstance, weakHausdorff_of_t2 (ULift.{u} unitInterval)⟩

private theorem isCGWH_of_homeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hY : IsCGWH Y) : IsCGWH X := by
  have : CompactlyGeneratedSpace Y := hY.1
  have : CompactlyGeneratedSpace X := cg_of_isQuotientMap e.symm.isQuotientMap
  refine ⟨inferInstance, fun K _ hKc hKt2 f hf => ?_⟩
  have hcl : IsClosed (Set.range (e ∘ f)) := hY.2 K hKc hKt2 (e ∘ f) (e.continuous.comp hf)
  have hpre : e ⁻¹' Set.range (e ∘ f) = Set.range f := by
    ext x
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective hk⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  rw [← hpre]
  exact hcl.preimage e.continuous

/-! ### Section 3: Standard join model and `G`-equivariant homeomorphism with `PushoutJoin` -/

private abbrev JoinDom (E G : Type u) : Type u :=
  CGProd (CGProd E G) (ULift.{u} unitInterval)

private def stdJoinRel (E G : Type u) (p q : JoinDom E G) : Prop :=
  p.snd.down = q.snd.down ∧
    ((p.snd.down = 0 ∧ p.fst.snd = q.fst.snd) ∨
     (p.snd.down = 1 ∧ p.fst.fst = q.fst.fst) ∨
     p.fst = q.fst)

private theorem zero_ne_one_I : (0 : unitInterval) ≠ (1 : unitInterval) := by
  intro h
  have : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at this

private def stdJoinSetoid (E G : Type u) : Setoid (JoinDom E G) where
  r := stdJoinRel E G
  iseqv := by
    refine ⟨fun p => ⟨rfl, Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
    · rintro p q ⟨ht, h⟩
      refine ⟨ht.symm, ?_⟩
      rcases h with ⟨h0, hg⟩ | ⟨h1, he⟩ | hfg
      · exact Or.inl ⟨ht.symm.trans h0, hg.symm⟩
      · exact Or.inr (Or.inl ⟨ht.symm.trans h1, he.symm⟩)
      · exact Or.inr (Or.inr hfg.symm)
    · rintro p q r ⟨ht1, h1⟩ ⟨ht2, h2⟩
      refine ⟨ht1.trans ht2, ?_⟩
      by_cases h0 : p.snd.down = 0
      · have hq0 : q.snd.down = 0 := ht1.symm.trans h0
        have hg1 : p.fst.snd = q.fst.snd := by
          rcases h1 with ⟨_, hg⟩ | ⟨h1', _⟩ | hfg
          · exact hg
          · exact (zero_ne_one_I (h0.symm.trans h1')).elim
          · exact congrArg CGProd.snd hfg
        have hg2 : q.fst.snd = r.fst.snd := by
          rcases h2 with ⟨_, hg⟩ | ⟨h1', _⟩ | hfg
          · exact hg
          · exact (zero_ne_one_I (hq0.symm.trans h1')).elim
          · exact congrArg CGProd.snd hfg
        exact Or.inl ⟨h0, hg1.trans hg2⟩
      · by_cases h1p : p.snd.down = 1
        · have hq1 : q.snd.down = 1 := ht1.symm.trans h1p
          have he1 : p.fst.fst = q.fst.fst := by
            rcases h1 with ⟨h0', _⟩ | ⟨_, he⟩ | hfg
            · exact (h0 h0').elim
            · exact he
            · exact congrArg CGProd.fst hfg
          have he2 : q.fst.fst = r.fst.fst := by
            rcases h2 with ⟨h0', _⟩ | ⟨_, he⟩ | hfg
            · exact (zero_ne_one_I (h0'.symm.trans hq1)).elim
            · exact he
            · exact congrArg CGProd.fst hfg
          exact Or.inr (Or.inl ⟨h1p, he1.trans he2⟩)
        · have hq0 : q.snd.down ≠ 0 := fun e => h0 (ht1.trans e)
          have hq1 : q.snd.down ≠ 1 := fun e => h1p (ht1.trans e)
          have hfg1 : p.fst = q.fst := by
            rcases h1 with ⟨h0', _⟩ | ⟨h1', _⟩ | hfg
            · exact (h0 h0').elim
            · exact (h1p h1').elim
            · exact hfg
          have hfg2 : q.fst = r.fst := by
            rcases h2 with ⟨h0', _⟩ | ⟨h1', _⟩ | hfg
            · exact (hq0 h0').elim
            · exact (hq1 h1').elim
            · exact hfg
          exact Or.inr (Or.inr (hfg1.trans hfg2))

private abbrev StdJoin (E G : Type u) : Type u :=
  Quotient (stdJoinSetoid E G)

private instance instTopStdJoin (E G : Type u) [TopologicalSpace E] [TopologicalSpace G] :
    TopologicalSpace (StdJoin E G) :=
  instTopologicalSpaceQuotient

private theorem isCGWH_stdJoin {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (hE : IsCGWH E) (hG : IsCGWH G) : IsCGWH (StdJoin E G) := by
  have hDom : IsCGWH (JoinDom E G) := isCGWH_cgProd (isCGWH_cgProd hE hG) isCGWH_uliftI
  have : CompactlyGeneratedSpace (JoinDom E G) := hDom.1
  refine isCGWH_of_isQuotientMap ⟨⟨rfl⟩, Quotient.exists_rep⟩ ?_
  have : CompactlyGeneratedSpace (CGProd (JoinDom E G) (JoinDom E G)) :=
    cg_cgProd (JoinDom E G) (JoinDom E G)
  have ht1 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.fst.snd.down) :=
    continuous_uliftDown.comp (continuous_cgProd_snd.comp continuous_cgProd_fst)
  have ht2 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.snd.snd.down) :=
    continuous_uliftDown.comp (continuous_cgProd_snd.comp continuous_cgProd_snd)
  have he1 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.fst.fst.fst) :=
    continuous_cgProd_fst.comp (continuous_cgProd_fst.comp continuous_cgProd_fst)
  have he2 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.snd.fst.fst) :=
    continuous_cgProd_fst.comp (continuous_cgProd_fst.comp continuous_cgProd_snd)
  have hg1 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.fst.fst.snd) :=
    continuous_cgProd_snd.comp (continuous_cgProd_fst.comp continuous_cgProd_fst)
  have hg2 : Continuous (fun r : CGProd (JoinDom E G) (JoinDom E G) => r.snd.fst.snd) :=
    continuous_cgProd_snd.comp (continuous_cgProd_fst.comp continuous_cgProd_snd)
  have hC0 : IsClosed {r : CGProd (JoinDom E G) (JoinDom E G) |
      r.fst.snd.down = 0 ∧ r.snd.snd.down = 0 ∧ r.fst.fst.snd = r.snd.fst.snd} :=
    (isClosed_eq ht1 continuous_const).inter
      ((isClosed_eq ht2 continuous_const).inter (isClosed_eq_cg_of_weakHausdorff hG.2 hg1 hg2))
  have hC1 : IsClosed {r : CGProd (JoinDom E G) (JoinDom E G) |
      r.fst.snd.down = 1 ∧ r.snd.snd.down = 1 ∧ r.fst.fst.fst = r.snd.fst.fst} :=
    (isClosed_eq ht1 continuous_const).inter
      ((isClosed_eq ht2 continuous_const).inter (isClosed_eq_cg_of_weakHausdorff hE.2 he1 he2))
  have hCd : IsClosed {r : CGProd (JoinDom E G) (JoinDom E G) | r.fst = r.snd} :=
    isClosed_diag_of_weakHausdorff hDom.2
  have heq : {r : CGProd (JoinDom E G) (JoinDom E G) |
      Quotient.mk (stdJoinSetoid E G) r.fst = Quotient.mk (stdJoinSetoid E G) r.snd} =
      {r | r.fst.snd.down = 0 ∧ r.snd.snd.down = 0 ∧ r.fst.fst.snd = r.snd.fst.snd} ∪
      {r | r.fst.snd.down = 1 ∧ r.snd.snd.down = 1 ∧ r.fst.fst.fst = r.snd.fst.fst} ∪
      {r | r.fst = r.snd} := by
    ext r
    simp only [Quotient.eq, Set.mem_union]
    change stdJoinRel E G r.fst r.snd ↔ _
    unfold stdJoinRel
    constructor
    · rintro ⟨ht, ⟨h0, hg⟩ | ⟨h1, he⟩ | hfg⟩
      · exact Or.inl (Or.inl ⟨h0, ht.symm.trans h0, hg⟩)
      · exact Or.inl (Or.inr ⟨h1, ht.symm.trans h1, he⟩)
      · exact Or.inr (cgProd_ext hfg (congrArg ULift.up ht))
    · rintro ((⟨h0, h0', hg⟩ | ⟨h1, h1', he⟩) | hpr)
      · exact ⟨h0.trans h0'.symm, Or.inl ⟨h0, hg⟩⟩
      · exact ⟨h1.trans h1'.symm, Or.inr (Or.inl ⟨h1, he⟩)⟩
      · rw [hpr]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  change IsClosed {r : CGProd (JoinDom E G) (JoinDom E G) |
    Quotient.mk (stdJoinSetoid E G) r.fst = Quotient.mk (stdJoinSetoid E G) r.snd}
  rw [heq]
  exact (hC0.union hC1).union hCd

private noncomputable def upperHalfI (s : unitInterval) : unitInterval :=
  ⟨(1 + s.1) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

private noncomputable def lowerHalfI (s : unitInterval) : unitInterval :=
  ⟨(1 - s.1) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

private theorem continuous_upperHalfI : Continuous upperHalfI :=
  ((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _

private theorem continuous_lowerHalfI : Continuous lowerHalfI :=
  ((continuous_const.sub continuous_subtype_val).div_const 2).subtype_mk _

private noncomputable def clampI (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private theorem continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clampI_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (clampI r : ℝ) = r :=
  (max_eq_right (le_min zero_le_one hr.1)).trans (min_eq_right hr.2)

private noncomputable def toStdInl {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (p : CGProd E (Cone G)) : StdJoin E G :=
  Quotient.liftOn p.snd
    (fun q => Quotient.mk (stdJoinSetoid E G)
      ⟨⟨p.fst, q.fst⟩, ULift.up (upperHalfI q.snd.down)⟩)
    (by
      intro q₁ q₂ hq
      apply Quotient.sound
      rcases hq with rfl | ⟨h1, h2⟩
      · exact (stdJoinSetoid E G).refl _
      · have hu1 : upperHalfI q₁.snd.down = 1 := by
          apply Subtype.ext
          change (1 + (q₁.snd.down : ℝ)) / 2 = 1
          rw [h1]; norm_num
        have hu2 : upperHalfI q₂.snd.down = 1 := by
          apply Subtype.ext
          change (1 + (q₂.snd.down : ℝ)) / 2 = 1
          rw [h2]; norm_num
        exact ⟨hu1.trans hu2.symm, Or.inr (Or.inl ⟨hu1, rfl⟩)⟩)

private noncomputable def toStdInr {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (p : CGProd (Cone E) G) : StdJoin E G :=
  Quotient.liftOn p.fst
    (fun q => Quotient.mk (stdJoinSetoid E G)
      ⟨⟨q.fst, p.snd⟩, ULift.up (lowerHalfI q.snd.down)⟩)
    (by
      intro q₁ q₂ hq
      apply Quotient.sound
      rcases hq with rfl | ⟨h1, h2⟩
      · exact (stdJoinSetoid E G).refl _
      · have hl1 : lowerHalfI q₁.snd.down = 0 := by
          apply Subtype.ext
          change (1 - (q₁.snd.down : ℝ)) / 2 = 0
          rw [h1]; norm_num
        have hl2 : lowerHalfI q₂.snd.down = 0 := by
          apply Subtype.ext
          change (1 - (q₂.snd.down : ℝ)) / 2 = 0
          rw [h2]; norm_num
        exact ⟨hl1.trans hl2.symm, Or.inl ⟨hl1, rfl⟩⟩)

private noncomputable def toStdJoin {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (z : PushoutJoin E G) : StdJoin E G :=
  Quot.lift (Sum.elim toStdInl toStdInr)
    (by
      rintro _ _ ⟨e, g, rfl, rfl⟩
      apply Quotient.sound
      have heq : upperHalfI 0 = lowerHalfI 0 := by
        apply Subtype.ext
        change (1 + (0 : ℝ)) / 2 = (1 - (0 : ℝ)) / 2
        norm_num
      exact ⟨heq, Or.inr (Or.inr rfl)⟩)
    z

private theorem continuous_toStdJoin {E G : Type u}
    [TopologicalSpace E] [CompactlyGeneratedSpace E]
    [TopologicalSpace G] [CompactlyGeneratedSpace G] :
    Continuous (toStdJoin : PushoutJoin E G → StdJoin E G) := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · have : CompactlyGeneratedSpace (CGProd G (ULift.{u} unitInterval)) :=
      cg_cgProd G (ULift.{u} unitInterval)
    have hq : Topology.IsQuotientMap
        (fun p : CGProd E (CGProd G (ULift.{u} unitInterval)) =>
          (⟨p.fst, Quotient.mk (coneSetoid G) p.snd⟩ : CGProd E (Cone G))) :=
      isQuotientMap_cgProd_right ⟨⟨rfl⟩, Quotient.exists_rep⟩
    rw [hq.continuous_iff]
    have := cg_cgProd E (CGProd G (ULift.{u} unitInterval))
    have hpair : Continuous
        (fun p : CGProd E (CGProd G (ULift.{u} unitInterval)) =>
          (⟨p.fst, p.snd.fst⟩ : CGProd E G)) :=
      continuous_cgProd_mk continuous_cgProd_fst
        (continuous_cgProd_fst.comp continuous_cgProd_snd)
    have ht : Continuous
        (fun p : CGProd E (CGProd G (ULift.{u} unitInterval)) =>
          ULift.up.{u} (upperHalfI p.snd.snd.down)) :=
      continuous_uliftUp.comp (continuous_upperHalfI.comp
        (continuous_uliftDown.comp (continuous_cgProd_snd.comp continuous_cgProd_snd)))
    exact continuous_quotient_mk'.comp (continuous_cgProd_mk hpair ht)
  · have : CompactlyGeneratedSpace (CGProd E (ULift.{u} unitInterval)) :=
      cg_cgProd E (ULift.{u} unitInterval)
    have hq : Topology.IsQuotientMap
        (fun p : CGProd (CGProd E (ULift.{u} unitInterval)) G =>
          (⟨Quotient.mk (coneSetoid E) p.fst, p.snd⟩ : CGProd (Cone E) G)) :=
      isQuotientMap_cgProd_left ⟨⟨rfl⟩, Quotient.exists_rep⟩
    rw [hq.continuous_iff]
    have := cg_cgProd (CGProd E (ULift.{u} unitInterval)) G
    have hpair : Continuous
        (fun p : CGProd (CGProd E (ULift.{u} unitInterval)) G =>
          (⟨p.fst.fst, p.snd⟩ : CGProd E G)) :=
      continuous_cgProd_mk (continuous_cgProd_fst.comp continuous_cgProd_fst)
        continuous_cgProd_snd
    have ht : Continuous
        (fun p : CGProd (CGProd E (ULift.{u} unitInterval)) G =>
          ULift.up.{u} (lowerHalfI p.fst.snd.down)) :=
      continuous_uliftUp.comp (continuous_lowerHalfI.comp
        (continuous_uliftDown.comp (continuous_cgProd_snd.comp continuous_cgProd_fst)))
    exact continuous_quotient_mk'.comp (continuous_cgProd_mk hpair ht)

private theorem continuous_of_closed_cover {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B]
    {C₁ C₂ : Set A} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hcov : ∀ a : A, a ∈ C₁ ∨ a ∈ C₂)
    {f f₁ f₂ : A → B} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq₁ : ∀ a ∈ C₁, f a = f₁ a) (heq₂ : ∀ a ∈ C₂, f a = f₂ a) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro S hS
  have hpre : f ⁻¹' S = (C₁ ∩ f₁ ⁻¹' S) ∪ (C₂ ∩ f₂ ⁻¹' S) := by
    ext a
    constructor
    · intro ha
      rcases hcov a with h1 | h2
      · refine Or.inl ⟨h1, ?_⟩; change f₁ a ∈ S; rwa [← heq₁ a h1]
      · refine Or.inr ⟨h2, ?_⟩; change f₂ a ∈ S; rwa [← heq₂ a h2]
    · rintro (⟨h1, ha⟩ | ⟨h2, ha⟩)
      · change f a ∈ S; rwa [heq₁ a h1]
      · change f a ∈ S; rwa [heq₂ a h2]
  rw [hpre]
  exact (hC₁.inter (hS.preimage hf₁)).union (hC₂.inter (hS.preimage hf₂))

private noncomputable def fromStdBranchL {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] (p : JoinDom E G) : PushoutJoin E G :=
  Quot.mk (joinRel E G) (Sum.inr
    ⟨Quotient.mk (coneSetoid E)
      ⟨p.fst.fst, ULift.up (clampI (1 - 2 * (p.snd.down : ℝ)))⟩, p.fst.snd⟩)

private noncomputable def fromStdBranchR {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] (p : JoinDom E G) : PushoutJoin E G :=
  Quot.mk (joinRel E G) (Sum.inl
    ⟨p.fst.fst, Quotient.mk (coneSetoid G)
      ⟨p.fst.snd, ULift.up (clampI (2 * (p.snd.down : ℝ) - 1))⟩⟩)

private noncomputable def fromStdUp {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] (p : JoinDom E G) : PushoutJoin E G :=
  if (p.snd.down : ℝ) ≤ 1 / 2 then fromStdBranchL p else fromStdBranchR p

private theorem fromStdBranch_half {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (p : JoinDom E G) (hh : (p.snd.down : ℝ) = 1 / 2) :
    fromStdBranchL p = fromStdBranchR p := by
  have hc1 : clampI (1 - 2 * (p.snd.down : ℝ)) = 0 := by
    apply Subtype.ext
    change (clampI (1 - 2 * (p.snd.down : ℝ)) : ℝ) = 0
    rw [clampI_of_mem (by constructor <;> linarith)]; linarith
  have hc2 : clampI (2 * (p.snd.down : ℝ) - 1) = 0 := by
    apply Subtype.ext
    change (clampI (2 * (p.snd.down : ℝ) - 1) : ℝ) = 0
    rw [clampI_of_mem (by constructor <;> linarith)]; linarith
  unfold fromStdBranchL fromStdBranchR
  rw [hc1, hc2]
  exact (Quot.sound ⟨p.fst.fst, p.fst.snd, rfl, rfl⟩).symm

private theorem continuous_fromStdUp {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] :
    Continuous (fromStdUp : JoinDom E G → PushoutJoin E G) := by
  have : CompactlyGeneratedSpace (JoinDom E G) := cg_cgProd (CGProd E G) (ULift.{u} unitInterval)
  have ht : Continuous (fun p : JoinDom E G => (p.snd.down : ℝ)) :=
    continuous_subtype_val.comp (continuous_uliftDown.comp continuous_cgProd_snd)
  have he : Continuous (fun p : JoinDom E G => p.fst.fst) :=
    continuous_cgProd_fst.comp continuous_cgProd_fst
  have hg : Continuous (fun p : JoinDom E G => p.fst.snd) :=
    continuous_cgProd_snd.comp continuous_cgProd_fst
  have hfL : Continuous (fromStdBranchL : JoinDom E G → PushoutJoin E G) := by
    have hs : Continuous (fun p : JoinDom E G =>
        ULift.up.{u} (clampI (1 - 2 * (p.snd.down : ℝ)))) :=
      continuous_uliftUp.comp (continuous_clampI.comp
        (continuous_const.sub (continuous_const.mul ht)))
    have hcone : Continuous (fun p : JoinDom E G =>
        Quotient.mk (coneSetoid E)
          ⟨p.fst.fst, ULift.up (clampI (1 - 2 * (p.snd.down : ℝ)))⟩) :=
      continuous_quotient_mk'.comp (continuous_cgProd_mk he hs)
    exact continuous_quot_mk.comp (continuous_inr.comp (continuous_cgProd_mk hcone hg))
  have hfR : Continuous (fromStdBranchR : JoinDom E G → PushoutJoin E G) := by
    have hs : Continuous (fun p : JoinDom E G =>
        ULift.up.{u} (clampI (2 * (p.snd.down : ℝ) - 1))) :=
      continuous_uliftUp.comp (continuous_clampI.comp
        ((continuous_const.mul ht).sub continuous_const))
    have hcone : Continuous (fun p : JoinDom E G =>
        Quotient.mk (coneSetoid G)
          ⟨p.fst.snd, ULift.up (clampI (2 * (p.snd.down : ℝ) - 1))⟩) :=
      continuous_quotient_mk'.comp (continuous_cgProd_mk hg hs)
    exact continuous_quot_mk.comp (continuous_inl.comp (continuous_cgProd_mk he hcone))
  refine continuous_of_closed_cover
    (isClosed_le ht continuous_const) (isClosed_le continuous_const ht)
    (fun p => le_total (p.snd.down : ℝ) (1 / 2)) hfL hfR
    (fun p hp => if_pos hp) (fun p hp => ?_)
  unfold fromStdUp
  split_ifs with hle
  · exact fromStdBranch_half p (le_antisymm hle hp)
  · rfl

private noncomputable def fromStdJoin {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] (w : StdJoin E G) : PushoutJoin E G :=
  Quotient.liftOn w fromStdUp
    (by
      intro p q ⟨ht, h⟩
      rcases h with ⟨h0, hg⟩ | ⟨h1, he⟩ | hfg
      · have hp0 : (p.snd.down : ℝ) = 0 := congrArg Subtype.val h0
        have hq0 : (q.snd.down : ℝ) = 0 := by rw [← ht]; exact hp0
        have hc1 : clampI (1 - 2 * (p.snd.down : ℝ)) = 1 := by
          apply Subtype.ext
          rw [hp0, clampI_of_mem (by constructor <;> norm_num)]; norm_num
        have hc2 : clampI (1 - 2 * (q.snd.down : ℝ)) = 1 := by
          apply Subtype.ext
          rw [hq0, clampI_of_mem (by constructor <;> norm_num)]; norm_num
        unfold fromStdUp
        rw [if_pos (by linarith), if_pos (by linarith)]
        unfold fromStdBranchL
        rw [hc1, hc2, hg]
        have hcone : Quotient.mk (coneSetoid E) ⟨p.fst.fst, ULift.up 1⟩ =
            Quotient.mk (coneSetoid E) ⟨q.fst.fst, ULift.up 1⟩ :=
          Quotient.sound (Or.inr ⟨rfl, rfl⟩)
        rw [hcone]
      · have hp1 : (p.snd.down : ℝ) = 1 := congrArg Subtype.val h1
        have hq1 : (q.snd.down : ℝ) = 1 := by rw [← ht]; exact hp1
        have hc1 : clampI (2 * (p.snd.down : ℝ) - 1) = 1 := by
          apply Subtype.ext
          rw [hp1, clampI_of_mem (by constructor <;> norm_num)]; norm_num
        have hc2 : clampI (2 * (q.snd.down : ℝ) - 1) = 1 := by
          apply Subtype.ext
          rw [hq1, clampI_of_mem (by constructor <;> norm_num)]; norm_num
        unfold fromStdUp
        rw [if_neg (by linarith), if_neg (by linarith)]
        unfold fromStdBranchR
        rw [hc1, hc2, he]
        have hcone : Quotient.mk (coneSetoid G) ⟨p.fst.snd, ULift.up 1⟩ =
            Quotient.mk (coneSetoid G) ⟨q.fst.snd, ULift.up 1⟩ :=
          Quotient.sound (Or.inr ⟨rfl, rfl⟩)
        rw [hcone]
      · have hpq : p = q := cgProd_ext hfg (congrArg ULift.up ht)
        rw [hpq])

private noncomputable def pushoutJoinHomeoStd (E G : Type u)
    [TopologicalSpace E] [CompactlyGeneratedSpace E]
    [TopologicalSpace G] [CompactlyGeneratedSpace G] :
    PushoutJoin E G ≃ₜ StdJoin E G where
  toFun := toStdJoin
  invFun := fromStdJoin
  left_inv := by
    refine Quot.ind ?_
    rintro (⟨e, c⟩ | ⟨c, g⟩)
    · refine Quotient.inductionOn c fun q => ?_
      rcases q with ⟨g, ⟨s⟩⟩
      change fromStdUp ⟨⟨e, g⟩, ULift.up (upperHalfI s)⟩ =
        Quot.mk (joinRel E G) (Sum.inl ⟨e, Quotient.mk (coneSetoid G) ⟨g, ULift.up s⟩⟩)
      have hge : (1 : ℝ) / 2 ≤ (upperHalfI s : ℝ) := by
        change (1 : ℝ) / 2 ≤ (1 + s.1) / 2; linarith [s.2.1]
      have hbr : fromStdUp ⟨⟨e, g⟩, ULift.up (upperHalfI s)⟩ =
          fromStdBranchR ⟨⟨e, g⟩, ULift.up (upperHalfI s)⟩ := by
        unfold fromStdUp
        split_ifs with hle
        · exact fromStdBranch_half _ (le_antisymm hle hge)
        · rfl
      rw [hbr]
      unfold fromStdBranchR
      have hcs : clampI (2 * (upperHalfI s : ℝ) - 1) = s := by
        apply Subtype.ext
        have heq : 2 * (upperHalfI s : ℝ) - 1 = s.1 := by
          change 2 * ((1 + s.1) / 2) - 1 = s.1; ring
        rw [heq, clampI_of_mem s.2]
      rw [hcs]
    · refine Quotient.inductionOn c fun q => ?_
      rcases q with ⟨e, ⟨s⟩⟩
      change fromStdUp ⟨⟨e, g⟩, ULift.up (lowerHalfI s)⟩ =
        Quot.mk (joinRel E G) (Sum.inr ⟨Quotient.mk (coneSetoid E) ⟨e, ULift.up s⟩, g⟩)
      have hle : (lowerHalfI s : ℝ) ≤ 1 / 2 := by
        change (1 - s.1) / 2 ≤ 1 / 2; linarith [s.2.1]
      unfold fromStdUp
      rw [if_pos hle]
      unfold fromStdBranchL
      have hcs : clampI (1 - 2 * (lowerHalfI s : ℝ)) = s := by
        apply Subtype.ext
        have heq : 1 - 2 * (lowerHalfI s : ℝ) = s.1 := by
          change 1 - 2 * ((1 - s.1) / 2) = s.1; ring
        rw [heq, clampI_of_mem s.2]
      rw [hcs]
  right_inv := by
    refine Quotient.ind fun p => ?_
    rcases p with ⟨⟨e, g⟩, ⟨t⟩⟩
    change toStdJoin (fromStdUp ⟨⟨e, g⟩, ULift.up t⟩) =
      Quotient.mk (stdJoinSetoid E G) ⟨⟨e, g⟩, ULift.up t⟩
    unfold fromStdUp
    split_ifs with hle
    · unfold fromStdBranchL
      change Quotient.mk (stdJoinSetoid E G)
          ⟨⟨e, g⟩, ULift.up (lowerHalfI (clampI (1 - 2 * t.1)))⟩ =
        Quotient.mk (stdJoinSetoid E G) ⟨⟨e, g⟩, ULift.up t⟩
      have hlt : lowerHalfI (clampI (1 - 2 * t.1)) = t := by
        apply Subtype.ext
        change (1 - (clampI (1 - 2 * t.1) : ℝ)) / 2 = t.1
        rw [clampI_of_mem (by constructor <;> linarith [t.2.1])]; ring
      rw [hlt]
    · push Not at hle
      unfold fromStdBranchR
      change Quotient.mk (stdJoinSetoid E G)
          ⟨⟨e, g⟩, ULift.up (upperHalfI (clampI (2 * t.1 - 1)))⟩ =
        Quotient.mk (stdJoinSetoid E G) ⟨⟨e, g⟩, ULift.up t⟩
      have hut : upperHalfI (clampI (2 * t.1 - 1)) = t := by
        apply Subtype.ext
        change (1 + (clampI (2 * t.1 - 1) : ℝ)) / 2 = t.1
        rw [clampI_of_mem (by constructor <;> linarith [t.2.2])]; ring
      rw [hut]
  continuous_toFun := continuous_toStdJoin
  continuous_invFun := continuous_fromStdUp.quotient_lift _

private def stdJoinAct {E G : Type u} [TopologicalSpace E] [TopologicalSpace G] [Group G]
    (act : E → G → E) (w : StdJoin E G) (h : G) : StdJoin E G :=
  Quotient.liftOn w
    (fun p => Quotient.mk (stdJoinSetoid E G)
      ⟨⟨act p.fst.fst h, p.fst.snd * h⟩, p.snd⟩)
    (by
      intro p q ⟨ht, hrel⟩
      apply Quotient.sound
      refine ⟨ht, ?_⟩
      rcases hrel with ⟨h0, hg⟩ | ⟨h1, he⟩ | hfg
      · exact Or.inl ⟨h0, congrArg (· * h) hg⟩
      · exact Or.inr (Or.inl ⟨h1, congrArg (fun x => act x h) he⟩)
      · exact Or.inr (Or.inr (cgProd_ext (congrArg (fun x => act x h) (congrArg CGProd.fst hfg))
          (congrArg (· * h) (congrArg CGProd.snd hfg)))))

private theorem toStdJoin_equivariant {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] [Group G]
    (act : E → G → E) (z : PushoutJoin E G) (h : G) :
    toStdJoin (joinRightAct act z h) = stdJoinAct act (toStdJoin z) h := by
  refine Quot.inductionOn z ?_
  rintro (⟨e, c⟩ | ⟨c, g⟩)
  · refine Quotient.inductionOn c fun q => rfl
  · refine Quotient.inductionOn c fun q => rfl

private theorem continuous_stdJoinAct {E G : Type u}
    [TopologicalSpace E] [TopologicalSpace G] [Group G]
    (hG : IsCGWHGroup G) {act : E → G → E}
    (hact : Continuous (fun q : CGProd E G => act q.fst q.snd)) :
    Continuous (fun r : CGProd (StdJoin E G) G => stdJoinAct act r.fst r.snd) := by
  have : CompactlyGeneratedSpace G := hG.1.1
  have : CompactlyGeneratedSpace (JoinDom E G) := cg_cgProd (CGProd E G) (ULift.{u} unitInterval)
  have hq : Topology.IsQuotientMap
      (fun r : CGProd (JoinDom E G) G =>
        (⟨Quotient.mk (stdJoinSetoid E G) r.fst, r.snd⟩ : CGProd (StdJoin E G) G)) :=
    isQuotientMap_cgProd_left ⟨⟨rfl⟩, Quotient.exists_rep⟩
  rw [hq.continuous_iff]
  have : CompactlyGeneratedSpace (CGProd (JoinDom E G) G) := cg_cgProd (JoinDom E G) G
  have he : Continuous (fun r : CGProd (JoinDom E G) G => r.fst.fst.fst) :=
    continuous_cgProd_fst.comp (continuous_cgProd_fst.comp continuous_cgProd_fst)
  have hg : Continuous (fun r : CGProd (JoinDom E G) G => r.fst.fst.snd) :=
    continuous_cgProd_snd.comp (continuous_cgProd_fst.comp continuous_cgProd_fst)
  have ht : Continuous (fun r : CGProd (JoinDom E G) G => r.fst.snd) :=
    continuous_cgProd_snd.comp continuous_cgProd_fst
  have hh : Continuous (fun r : CGProd (JoinDom E G) G => r.snd) :=
    continuous_cgProd_snd
  have he' : Continuous (fun r : CGProd (JoinDom E G) G => act r.fst.fst.fst r.snd) :=
    hact.comp (continuous_cgProd_mk he hh)
  have hg' : Continuous (fun r : CGProd (JoinDom E G) G => r.fst.fst.snd * r.snd) :=
    hG.2.1.comp (continuous_cgProd_mk hg hh)
  exact continuous_quotient_mk'.comp (continuous_cgProd_mk (continuous_cgProd_mk he' hg') ht)

/-! ### Section 4: Equivariant coordinate covers and induction on `n` -/

/-- A CGWH right `G`-space equipped with a covering collection of continuous `G`-invariant
coordinates `τ : E → [0, 1]` whose positive loci carry continuous right `G`-equivariant
projections `π : {x | 0 < τ x} → G`. -/
private def HasEquivCoordCover {G E : Type u} [TopologicalSpace G] [Group G]
    [TopologicalSpace E] (act : E → G → E) : Prop :=
  IsCGWH E ∧
    (∀ x : E, act x 1 = x) ∧
    (∀ (x : E) (g h : G), act (act x g) h = act x (g * h)) ∧
    Continuous (fun q : CGProd E G => act q.fst q.snd) ∧
    ∀ x₀ : E, ∃ τ : E → unitInterval,
      Continuous τ ∧
      (∀ (x : E) (g : G), τ (act x g) = τ x) ∧
      0 < (τ x₀ : ℝ) ∧
      ∃ π : {x : E | 0 < (τ x : ℝ)} → G,
        Continuous π ∧
        ∀ (x : {x : E | 0 < (τ x : ℝ)}) (g : G)
          (hxg : 0 < (τ (act x.1 g) : ℝ)),
          π ⟨act x.1 g, hxg⟩ = π x * g

private theorem hasEquivCoordCover_of_equiv {G E E' : Type u}
    [TopologicalSpace G] [Group G] [TopologicalSpace E] [TopologicalSpace E']
    {act : E → G → E} {act' : E' → G → E'} (e : E ≃ₜ E')
    (heq : ∀ (x : E) (g : G), e (act x g) = act' (e x) g)
    (h' : HasEquivCoordCover act') : HasEquivCoordCover act := by
  rcases h' with ⟨hCGWH', hone', hmul', hcont', hcov'⟩
  have hCGWH : IsCGWH E := isCGWH_of_homeomorph e hCGWH'
  refine ⟨hCGWH, fun x => e.injective ((heq x 1).trans (hone' (e x))),
    fun x g h => e.injective ((heq _ h).trans ((congrArg (fun y => act' y h) (heq x g)).trans
      ((hmul' (e x) g h).trans (heq x (g * h)).symm))), ?_, ?_⟩
  · have hact_eq : (fun q : CGProd E G => act q.fst q.snd) =
        fun q : CGProd E G => e.symm (act' (e q.fst) q.snd) := by
      funext q
      apply e.injective
      rw [e.apply_symm_apply, heq]
    rw [hact_eq]
    exact e.symm.continuous.comp
      (hcont'.comp (continuous_cgProd_map e.continuous continuous_id))
  · intro x₀
    obtain ⟨τ', hτ'c, hτ'inv, hτ'pos, π', hπ'c, hπ'eq⟩ := hcov' (e x₀)
    refine ⟨fun x => τ' (e x), hτ'c.comp e.continuous,
      fun x g => (congrArg τ' (heq x g)).trans (hτ'inv (e x) g), hτ'pos, ?_⟩
    let j : {x : E | 0 < (τ' (e x) : ℝ)} → {y : E' | 0 < (τ' y : ℝ)} :=
      fun x => ⟨e x.1, x.2⟩
    have hj : Continuous j := (e.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2
    refine ⟨π' ∘ j, hπ'c.comp hj, fun x g hxg => ?_⟩
    have hjeq : j ⟨act x.1 g, hxg⟩ =
        ⟨act' (e x.1) g, by change 0 < (τ' (act' (e x.1) g) : ℝ); rw [hτ'inv]; exact x.2⟩ :=
      Subtype.ext (heq x.1 g)
    change π' (j ⟨act x.1 g, hxg⟩) = π' (j x) * g
    rw [hjeq]
    exact hπ'eq (j x) g _

private def stdJoinT {E G : Type u} [TopologicalSpace E] [TopologicalSpace G]
    (w : StdJoin E G) : unitInterval :=
  Quotient.liftOn w (fun p => p.snd.down) (fun _ _ h => h.1)

private theorem continuous_stdJoinT {E G : Type u} [TopologicalSpace E] [TopologicalSpace G] :
    Continuous (stdJoinT : StdJoin E G → unitInterval) :=
  (continuous_uliftDown.comp continuous_cgProd_snd).quotient_lift _

private theorem hasEquivCoordCover_stdJoin {G E : Type u}
    [TopologicalSpace G] [Group G] [TopologicalSpace E]
    (hG : IsCGWHGroup G) {act : E → G → E} (hE : HasEquivCoordCover act) :
    HasEquivCoordCover (stdJoinAct act) := by
  rcases hE with ⟨hECGWH, hone, hmul, hcont, hcov⟩
  refine ⟨isCGWH_stdJoin hECGWH hG.1, ?_, ?_, continuous_stdJoinAct hG hcont, ?_⟩
  · refine Quotient.ind fun p => ?_
    apply Quotient.sound
    exact ⟨rfl, Or.inr (Or.inr (cgProd_ext (hone p.fst.fst) (mul_one p.fst.snd)))⟩
  · intro w g h
    refine Quotient.inductionOn w fun p => ?_
    apply Quotient.sound
    exact ⟨rfl, Or.inr (Or.inr (cgProd_ext (hmul p.fst.fst g h) (mul_assoc p.fst.snd g h)))⟩
  · intro w₀
    let q : JoinDom E G → StdJoin E G := Quotient.mk (stdJoinSetoid E G)
    have hq : Topology.IsQuotientMap q := ⟨⟨rfl⟩, Quotient.exists_rep⟩
    by_cases ht0 : (stdJoinT w₀ : ℝ) = 0
    · let τ : StdJoin E G → unitInterval := fun w => unitInterval.symm (stdJoinT w)
      have hτc : Continuous τ := unitInterval.continuous_symm.comp continuous_stdJoinT
      have hτinv : ∀ (w : StdJoin E G) (g : G), τ (stdJoinAct act w g) = τ w := by
        intro w g; refine Quotient.inductionOn w fun _ => rfl
      have hτpos : 0 < (τ w₀ : ℝ) := by
        change 0 < 1 - (stdJoinT w₀ : ℝ); linarith
      let V : Set (StdJoin E G) := {w | 0 < (τ w : ℝ)}
      have hVo : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp hτc)
      have hqV : Topology.IsQuotientMap (fun p : q ⁻¹' V => (⟨q p.1, p.2⟩ : V)) :=
        isQuotientMap_restrict_open hq hVo
      have hwelldef : ∀ p₁ p₂ : JoinDom E G, p₁ ∈ q ⁻¹' V →
          stdJoinRel E G p₁ p₂ → p₁.fst.snd = p₂.fst.snd := by
        rintro p₁ p₂ hp₁ ⟨_, ⟨_, hg⟩ | ⟨h1, _⟩ | hfg⟩
        · exact hg
        · exfalso
          have hlt : 0 < 1 - (p₁.snd.down : ℝ) := hp₁
          have hp1 : (p₁.snd.down : ℝ) = 1 := congrArg Subtype.val h1
          linarith
        · exact congrArg CGProd.snd hfg
      let π : V → G := fun v => (Classical.choose (hqV.surjective v)).1.fst.snd
      have hπ_apply : ∀ p : q ⁻¹' V, π ⟨q p.1, p.2⟩ = p.1.fst.snd := fun p => by
        let c := Classical.choose (hqV.surjective (⟨q p.1, p.2⟩ : V))
        have hc : q c.1 = q p.1 := congrArg Subtype.val
          (Classical.choose_spec (hqV.surjective (⟨q p.1, p.2⟩ : V)))
        exact hwelldef c.1 p.1 c.2 (Quotient.exact hc)
      have hπc : Continuous π := by
        rw [hqV.continuous_iff]
        have hcomp : (π ∘ fun p : q ⁻¹' V => (⟨q p.1, p.2⟩ : V)) =
            fun p : q ⁻¹' V => p.1.fst.snd := funext hπ_apply
        rw [hcomp]
        exact continuous_cgProd_snd.comp (continuous_cgProd_fst.comp continuous_subtype_val)
      refine ⟨τ, hτc, hτinv, hτpos, π, hπc, fun v g hvg => ?_⟩
      rcases v with ⟨w, hw⟩
      revert hw hvg
      refine Quotient.inductionOn w fun p hp hpg => ?_
      let pg : JoinDom E G := ⟨⟨act p.fst.fst g, p.fst.snd * g⟩, p.snd⟩
      change π ⟨q pg, hpg⟩ = π ⟨q p, hp⟩ * g
      rw [hπ_apply ⟨pg, hpg⟩, hπ_apply ⟨p, hp⟩]
    · have htpos : 0 < (stdJoinT w₀ : ℝ) :=
        lt_of_le_of_ne (stdJoinT w₀).2.1 (Ne.symm ht0)
      obtain ⟨p₀, rfl⟩ := Quotient.exists_rep w₀
      obtain ⟨τE, hτEc, hτEinv, hτEpos, πE, hπEc, hπEeq⟩ := hcov p₀.fst.fst
      let τUp : JoinDom E G → unitInterval := fun p => p.snd.down * τE p.fst.fst
      let τ : StdJoin E G → unitInterval := fun w =>
        Quotient.liftOn w τUp
          (by
            rintro p₁ p₂ ⟨ht, ⟨h0, _⟩ | ⟨_, he⟩ | hfg⟩
            · apply Subtype.ext
              change (p₁.snd.down : ℝ) * (τE p₁.fst.fst : ℝ) =
                (p₂.snd.down : ℝ) * (τE p₂.fst.fst : ℝ)
              rw [← ht, h0]; simp
            · apply Subtype.ext
              change (p₁.snd.down : ℝ) * (τE p₁.fst.fst : ℝ) =
                (p₂.snd.down : ℝ) * (τE p₂.fst.fst : ℝ)
              rw [ht, he]
            · apply Subtype.ext
              change (p₁.snd.down : ℝ) * (τE p₁.fst.fst : ℝ) =
                (p₂.snd.down : ℝ) * (τE p₂.fst.fst : ℝ)
              rw [ht, congrArg CGProd.fst hfg])
      have hτUp_c : Continuous τUp :=
        (continuous_uliftDown.comp continuous_cgProd_snd).mul
          (hτEc.comp (continuous_cgProd_fst.comp continuous_cgProd_fst))
      have hτc : Continuous τ := hτUp_c.quotient_lift _
      have hτinv : ∀ (w : StdJoin E G) (g : G), τ (stdJoinAct act w g) = τ w := by
        intro w g
        refine Quotient.inductionOn w fun p => ?_
        apply Subtype.ext
        change (p.snd.down : ℝ) * (τE (act p.fst.fst g) : ℝ) =
          (p.snd.down : ℝ) * (τE p.fst.fst : ℝ)
        rw [hτEinv]
      have hτpos : 0 < (τ (Quotient.mk (stdJoinSetoid E G) p₀) : ℝ) :=
        mul_pos htpos hτEpos
      let V : Set (StdJoin E G) := {w | 0 < (τ w : ℝ)}
      have hVo : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp hτc)
      have hqV : Topology.IsQuotientMap (fun p : q ⁻¹' V => (⟨q p.1, p.2⟩ : V)) :=
        isQuotientMap_restrict_open hq hVo
      have hpE_pos : ∀ p : JoinDom E G, q p ∈ V → 0 < (τE p.fst.fst : ℝ) := by
        intro p hp
        have hmul_pos : 0 < (p.snd.down : ℝ) * (τE p.fst.fst : ℝ) := hp
        by_contra hle
        push Not at hle
        have hnonpos : (p.snd.down : ℝ) * (τE p.fst.fst : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos p.snd.down.2.1 hle
        linarith
      have hwelldef : ∀ p₁ p₂ : JoinDom E G, q p₁ ∈ V →
          stdJoinRel E G p₁ p₂ → p₁.fst.fst = p₂.fst.fst := by
        rintro p₁ p₂ hp₁ ⟨_, ⟨h0, _⟩ | ⟨_, he⟩ | hfg⟩
        · exfalso
          have hmul_pos : 0 < (p₁.snd.down : ℝ) * (τE p₁.fst.fst : ℝ) := hp₁
          have hp0 : (p₁.snd.down : ℝ) = 0 := congrArg Subtype.val h0
          rw [hp0, zero_mul] at hmul_pos
          exact lt_irrefl 0 hmul_pos
        · exact he
        · exact congrArg CGProd.fst hfg
      let prE : V → {e : E | 0 < (τE e : ℝ)} := fun v =>
        let c := Classical.choose (hqV.surjective v)
        ⟨c.1.fst.fst, hpE_pos c.1 c.2⟩
      have hprE_apply : ∀ p : q ⁻¹' V,
          prE ⟨q p.1, p.2⟩ = ⟨p.1.fst.fst, hpE_pos p.1 p.2⟩ := fun p => by
        let c := Classical.choose (hqV.surjective (⟨q p.1, p.2⟩ : V))
        have hc : q c.1 = q p.1 := congrArg Subtype.val
          (Classical.choose_spec (hqV.surjective (⟨q p.1, p.2⟩ : V)))
        exact Subtype.ext (hwelldef c.1 p.1 c.2 (Quotient.exact hc))
      have hprEc : Continuous prE := by
        rw [hqV.continuous_iff]
        have hcomp : (prE ∘ fun p : q ⁻¹' V => (⟨q p.1, p.2⟩ : V)) =
            fun p : q ⁻¹' V => (⟨p.1.fst.fst, hpE_pos p.1 p.2⟩ : {e : E | 0 < (τE e : ℝ)}) :=
          funext hprE_apply
        rw [hcomp]
        exact Continuous.subtype_mk
          (continuous_cgProd_fst.comp (continuous_cgProd_fst.comp continuous_subtype_val))
          (fun p => hpE_pos p.1 p.2)
      refine ⟨τ, hτc, hτinv, hτpos, πE ∘ prE, hπEc.comp hprEc, fun v g hvg => ?_⟩
      rcases v with ⟨w, hw⟩
      revert hw hvg
      refine Quotient.inductionOn w fun p hp hpg => ?_
      let pg : JoinDom E G := ⟨⟨act p.fst.fst g, p.fst.snd * g⟩, p.snd⟩
      change πE (prE ⟨q pg, hpg⟩) = πE (prE ⟨q p, hp⟩) * g
      rw [hprE_apply ⟨pg, hpg⟩, hprE_apply ⟨p, hp⟩]
      exact hπEeq ⟨p.fst.fst, hpE_pos p hp⟩ g (hpE_pos pg hpg)

private theorem hasEquivCoordCover_iteratedJoin (G : Type u)
    [TopologicalSpace G] [Group G] (hG : IsCGWHGroup G) :
    ∀ n : ℕ, HasEquivCoordCover (iteratedJoinAct G n)
  | 0 =>
      ⟨hG.1, fun (x : G) => mul_one x, fun (x g h : G) => mul_assoc x g h, hG.2.1, fun _ =>
        ⟨fun _ => 1, continuous_const, fun _ _ => rfl, zero_lt_one,
          fun x => x.1, continuous_subtype_val, fun _ _ _ => rfl⟩⟩
  | n + 1 => by
      have ih : HasEquivCoordCover (iteratedJoinAct G n) :=
        hasEquivCoordCover_iteratedJoin G hG n
      have : CompactlyGeneratedSpace (IteratedJoin G n) := ih.1.1
      have : CompactlyGeneratedSpace G := hG.1.1
      exact hasEquivCoordCover_of_equiv
        (pushoutJoinHomeoStd (IteratedJoin G n) G)
        (toStdJoin_equivariant (iteratedJoinAct G n))
        (hasEquivCoordCover_stdJoin hG ih)

/-! ### Section 5: From equivariant coordinate covers to locally trivial principal `G`-bundles -/

private theorem quot_orbit_eq_iff {G E : Type u} [Group G] {act : E → G → E}
    (hone : ∀ x : E, act x 1 = x)
    (hmul : ∀ (x : E) (g h : G), act (act x g) h = act x (g * h))
    (x y : E) :
    Quot.mk (fun a b : E => ∃ g : G, act a g = b) x =
      Quot.mk (fun a b : E => ∃ g : G, act a g = b) y ↔
      ∃ g : G, act x g = y := by
  constructor
  · intro hxy
    let s : Setoid E :=
      { r := fun a b => ∃ g : G, act a g = b
        iseqv :=
          ⟨fun a => ⟨1, hone a⟩,
           fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, hmul, mul_inv_cancel, hone]⟩,
           fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, by rw [← hmul, h₁, h₂]⟩⟩ }
    let proj : Quot (fun a b : E => ∃ g : G, act a g = b) → Quotient s :=
      Quot.lift (Quotient.mk s) fun _ _ h => Quotient.sound h
    exact Quotient.exact (congrArg proj hxy)
  · exact fun h => Quot.sound h

private theorem isCGWHPrincipalBundle_of_coordCover {G E : Type u}
    [TopologicalSpace G] [Group G] [TopologicalSpace E]
    (hG : IsCGWHGroup G) {act : E → G → E} (hE : HasEquivCoordCover act) :
    IsCGWHPrincipalBundle act (Quot.mk (fun a b : E => ∃ g : G, act a g = b)) := by
  rcases hE with ⟨hECGWH, hone, hmul, hcont, hcov⟩
  have : CompactlyGeneratedSpace E := hECGWH.1
  have : CompactlyGeneratedSpace G := hG.1.1
  let r : E → E → Prop := fun a b => ∃ g : G, act a g = b
  let p : E → Quot r := Quot.mk r
  have hp_quot : Topology.IsQuotientMap p := ⟨⟨rfl⟩, Quot.exists_rep⟩
  have hp_iff : ∀ x y : E, p x = p y ↔ ∃ g : G, act x g = y :=
    quot_orbit_eq_iff hone hmul
  have hfree : ∀ (x : E) (g : G), act x g = x → g = 1 := by
    intro x g hxg
    obtain ⟨τ, _, _, hτpos, π, _, hπeq⟩ := hcov x
    have hmul_eq : π ⟨x, hτpos⟩ * g = π ⟨x, hτpos⟩ * 1 := by
      rw [mul_one, ← hπeq ⟨x, hτpos⟩ g (by rw [hxg]; exact hτpos)]
      exact congrArg π (Subtype.ext hxg)
    exact mul_left_cancel hmul_eq
  have hBCGWH : IsCGWH (Quot r) := by
    refine isCGWH_of_isQuotientMap hp_quot ?_
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q₀ hq₀
    obtain ⟨τ, hτc, hτinv, hτpos, π, hπc, hπeq⟩ := hcov q₀.fst
    by_cases hy : (τ q₀.snd : ℝ) = 0
    · let W : Set (CGProd E E) := {q | τ q.fst ≠ τ q.snd}
      have hWo : IsOpen W :=
        (isClosed_eq (hτc.comp continuous_cgProd_fst)
          (hτc.comp continuous_cgProd_snd)).isOpen_compl
      refine ⟨W, ?_, hWo, ?_⟩
      · intro q hq hrel
        obtain ⟨g, hg⟩ := (hp_iff q.fst q.snd).1 hrel
        apply hq
        rw [← hg, hτinv]
      · intro heq
        have : (τ q₀.fst : ℝ) = (τ q₀.snd : ℝ) := congrArg Subtype.val heq
        linarith
    · have hypos : 0 < (τ q₀.snd : ℝ) := lt_of_le_of_ne (τ q₀.snd).2.1 (Ne.symm hy)
      let V : Set E := {x | 0 < (τ x : ℝ)}
      have hVo : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp hτc)
      let Ω : Set (CGProd E E) := {q | q.fst ∈ V ∧ q.snd ∈ V}
      have hΩo : IsOpen Ω :=
        (hVo.preimage continuous_cgProd_fst).inter (hVo.preimage continuous_cgProd_snd)
      have : CompactlyGeneratedSpace (CGProd E E) := cg_cgProd E E
      have : CompactlyGeneratedSpace Ω := cg_of_isOpen hΩo
      let gMap : Ω → G := fun q => (π ⟨q.1.fst, q.2.1⟩)⁻¹ * π ⟨q.1.snd, q.2.2⟩
      have hπ1 : Continuous (fun q : Ω => π ⟨q.1.fst, q.2.1⟩) :=
        hπc.comp ((continuous_cgProd_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1)
      have hπ2 : Continuous (fun q : Ω => π ⟨q.1.snd, q.2.2⟩) :=
        hπc.comp ((continuous_cgProd_snd.comp continuous_subtype_val).subtype_mk fun q => q.2.2)
      have hgMap : Continuous gMap :=
        hG.2.1.comp (continuous_cgProd_mk (hG.2.2.comp hπ1) hπ2)
      let fMap : Ω → E := fun q => act q.1.fst (gMap q)
      have hfMap : Continuous fMap :=
        hcont.comp (continuous_cgProd_mk
          (continuous_cgProd_fst.comp continuous_subtype_val) hgMap)
      have hcl_eq : IsClosed {q : Ω | fMap q = q.1.snd} :=
        isClosed_eq_cg_of_weakHausdorff hECGWH.2 hfMap
          (continuous_cgProd_snd.comp continuous_subtype_val)
      have hWo : IsOpen ((Subtype.val : Ω → CGProd E E) '' ({q : Ω | fMap q = q.1.snd}ᶜ)) :=
        hΩo.isOpenMap_subtype_val _ hcl_eq.isOpen_compl
      refine ⟨_, ?_, hWo, ?_⟩
      · rintro _ ⟨q, hneq, rfl⟩ hrel
        obtain ⟨g, hg⟩ := (hp_iff q.1.fst q.1.snd).1 hrel
        apply hneq
        have hπg : π ⟨q.1.snd, q.2.2⟩ = π ⟨q.1.fst, q.2.1⟩ * g := by
          have : (⟨q.1.snd, q.2.2⟩ : V) = ⟨act q.1.fst g, by rw [hg]; exact q.2.2⟩ :=
            Subtype.ext hg.symm
          rw [this]
          exact hπeq ⟨q.1.fst, q.2.1⟩ g _
        have hgeq : gMap q = g := by
          change (π ⟨q.1.fst, q.2.1⟩)⁻¹ * π ⟨q.1.snd, q.2.2⟩ = g
          rw [hπg, inv_mul_cancel_left]
        change act q.1.fst (gMap q) = q.1.snd
        rw [hgeq, hg]
      · refine ⟨⟨q₀, hτpos, hypos⟩, fun heq => hq₀ ?_, rfl⟩
        exact (hp_iff q₀.fst q₀.snd).2 ⟨gMap ⟨q₀, hτpos, hypos⟩, heq⟩
  refine ⟨hECGWH, hBCGWH, hone, hmul, hfree, hcont, hp_quot, hp_iff, ?_⟩
  intro b
  obtain ⟨x₀, rfl⟩ := hp_quot.surjective b
  obtain ⟨τ, hτc, hτinv, hτpos, π, hπc, hπeq⟩ := hcov x₀
  let V : Set E := {x | 0 < (τ x : ℝ)}
  have hVo : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp hτc)
  let U : Set (Quot r) := p '' V
  have hpreU : p ⁻¹' U = V := by
    ext x
    constructor
    · rintro ⟨y, hyV, hyx⟩
      obtain ⟨g, rfl⟩ := (hp_iff y x).1 hyx
      change 0 < (τ (act y g) : ℝ)
      rwa [hτinv]
    · intro hxV; exact ⟨x, hxV, rfl⟩
  have hUo : IsOpen U := hp_quot.isOpen_preimage.1 (by rwa [hpreU])
  have hbU : p x₀ ∈ U := ⟨x₀, hτpos, rfl⟩
  have hxV : ∀ x : p ⁻¹' U, x.1 ∈ V := fun x => (Set.ext_iff.1 hpreU x.1).1 x.2
  have hact_mem : ∀ (x : p ⁻¹' U) (g : G), act x.1 g ∈ p ⁻¹' U := by
    intro x g
    refine ⟨act x.1 g, ?_, rfl⟩
    change 0 < (τ (act x.1 g) : ℝ)
    rw [hτinv]
    exact hxV x
  let πU : p ⁻¹' U → G := fun x => π ⟨x.1, hxV x⟩
  have hπUc : Continuous πU := hπc.comp (continuous_subtype_val.subtype_mk hxV)
  have hπU_eq : ∀ (x : p ⁻¹' U) (g : G) (hxg : act x.1 g ∈ p ⁻¹' U),
      πU ⟨act x.1 g, hxg⟩ = πU x * g :=
    fun x g hxg => hπeq ⟨x.1, hxV x⟩ g (by rw [hτinv]; exact hxV x)
  have : CompactlyGeneratedSpace (p ⁻¹' U) := cg_of_isOpen (hUo.preimage hp_quot.continuous)
  have hpU_quot : Topology.IsQuotientMap (fun x : p ⁻¹' U => (⟨p x.1, x.2⟩ : U)) :=
    isQuotientMap_restrict_open hp_quot hUo
  let secUp : p ⁻¹' U → p ⁻¹' U := fun x => ⟨act x.1 (πU x)⁻¹, hact_mem x (πU x)⁻¹⟩
  have hsecUp_c : Continuous secUp :=
    (hcont.comp (continuous_cgProd_mk continuous_subtype_val
      (hG.2.2.comp hπUc))).subtype_mk _
  have hsecUp_inv : ∀ x y : p ⁻¹' U, p x.1 = p y.1 → secUp x = secUp y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := (hp_iff x.1 y.1).1 hxy
    apply Subtype.ext
    have hy_eq : y = ⟨act x.1 g, hact_mem x g⟩ := Subtype.ext hg.symm
    rw [hy_eq]
    change act x.1 (πU x)⁻¹ = act (act x.1 g) (πU ⟨act x.1 g, hact_mem x g⟩)⁻¹
    rw [hπU_eq, mul_inv_rev, hmul, mul_inv_cancel_left]
  let sec : U → p ⁻¹' U := fun u => secUp (Classical.choose (hpU_quot.surjective u))
  have hsec_apply : ∀ x : p ⁻¹' U, sec ⟨p x.1, x.2⟩ = secUp x := fun x => by
    have hch := Classical.choose_spec (hpU_quot.surjective (⟨p x.1, x.2⟩ : U))
    exact hsecUp_inv _ x (congrArg Subtype.val hch)
  have hsec_c : Continuous sec := by
    rw [hpU_quot.continuous_iff]
    have hcomp : (sec ∘ fun x : p ⁻¹' U => (⟨p x.1, x.2⟩ : U)) = secUp := funext hsec_apply
    rwa [hcomp]
  let toF : p ⁻¹' U → CGProd U G := fun x => ⟨⟨p x.1, x.2⟩, πU x⟩
  let invF : CGProd U G → p ⁻¹' U := fun q =>
    ⟨act (sec q.fst).1 q.snd, hact_mem (sec q.fst) q.snd⟩
  have htoF_c : Continuous toF :=
    continuous_cgProd_mk ((hp_quot.continuous.comp continuous_subtype_val).subtype_mk fun x => x.2)
      hπUc
  have hinvF_c : Continuous invF := by
    have : CompactlyGeneratedSpace (CGProd U G) := cg_cgProd U G
    exact (hcont.comp (continuous_cgProd_mk
      (continuous_subtype_val.comp (hsec_c.comp continuous_cgProd_fst))
      continuous_cgProd_snd)).subtype_mk _
  refine ⟨U, hUo, hbU,
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext
        change act (sec ⟨p x.1, x.2⟩).1 (πU x) = x.1
        rw [hsec_apply]
        change act (act x.1 (πU x)⁻¹) (πU x) = x.1
        rw [hmul, inv_mul_cancel, hone]
      right_inv := fun q => by
        obtain ⟨x, hx⟩ := hpU_quot.surjective q.fst
        have hsec_q : sec q.fst = secUp x := by rw [← hx]; exact hsec_apply x
        have hπ_sec : πU (sec q.fst) = 1 := by
          rw [hsec_q]
          change πU ⟨act x.1 (πU x)⁻¹, _⟩ = 1
          rw [hπU_eq, mul_inv_cancel]
        have hp_sec : p (sec q.fst).1 = q.fst.1 := by
          rw [hsec_q]
          have : p (act x.1 (πU x)⁻¹) = p x.1 :=
            ((hp_iff x.1 _).2 ⟨(πU x)⁻¹, rfl⟩).symm
          rw [this]
          exact congrArg Subtype.val hx
        refine cgProd_ext (Subtype.ext ?_) ?_
        · change p (act (sec q.fst).1 q.snd) = q.fst.1
          have : p (act (sec q.fst).1 q.snd) = p (sec q.fst).1 :=
            ((hp_iff (sec q.fst).1 _).2 ⟨q.snd, rfl⟩).symm
          rw [this, hp_sec]
        · change πU ⟨act (sec q.fst).1 q.snd, _⟩ = q.snd
          rw [hπU_eq, hπ_sec, one_mul]
      continuous_toFun := htoF_c
      continuous_invFun := hinvF_c },
    fun _ => rfl,
    fun x g hxg => by
      refine cgProd_ext (Subtype.ext ?_) (hπU_eq x g hxg)
      exact ((hp_iff x.1 (act x.1 g)).2 ⟨g, rfl⟩).symm⟩

end Mo52170Proof

theorem OMA.solution : type_of% @OMA.S_mo_52170.main := fun G _ _ hG n =>
  Mo52170Proof.isCGWHPrincipalBundle_of_coordCover hG
    (Mo52170Proof.hasEquivCoordCover_iteratedJoin G hG n)
