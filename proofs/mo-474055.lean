import OMAStatements.S_mo_474055

private lemma quotient_forward
    {X P : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P]
    (R : X → X → Prop) (hR_cl : IsClosed {xy : X × X | R xy.1 xy.2})
    (f : {x : X // R x x} → P) (hf_surj : Function.Surjective f)
    (hf_ord : ∀ x y, R x.val y.val ↔ f x ≤ f y) :
    ∃ (D : Set X) (t : TopologicalSpace P), letI := t
      IsClosed D ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
        ∃ g : D → P, Continuous g ∧ Function.Surjective g := by
  let D : Set X := {x : X | R x x}
  have hD_cl : IsClosed D := hR_cl.preimage (continuous_id.prodMk continuous_id)
  have : CompactSpace {x : X // R x x} := isCompact_iff_compactSpace.mp hD_cl.isCompact
  letI : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
  have hf_cont : Continuous f := continuous_coinduced_rng
  have h_closed_map : IsClosedMap f := by
    intro C hC
    rw [isClosed_coinduced]
    have heq : f ⁻¹' (f '' C) =
        Prod.fst '' {xy : {x : X // R x x} × {x : X // R x x} |
          xy.2 ∈ C ∧ R xy.1.val xy.2.val ∧ R xy.2.val xy.1.val} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, hyC, hyx⟩
        refine ⟨(x, y), ⟨hyC, ?_, ?_⟩, rfl⟩
        · exact (hf_ord x y).mpr (le_of_eq hyx.symm)
        · exact (hf_ord y x).mpr (le_of_eq hyx)
      · rintro ⟨⟨x', y⟩, ⟨hyC, hxy, hyx⟩, rfl⟩
        exact ⟨y, hyC, le_antisymm ((hf_ord y x').mp hyx) ((hf_ord x' y).mp hxy)⟩
    rw [heq]
    have hS_cl : IsClosed {xy : {x : X // R x x} × {x : X // R x x} |
        xy.2 ∈ C ∧ R xy.1.val xy.2.val ∧ R xy.2.val xy.1.val} := by
      have h1 : IsClosed {xy : {x : X // R x x} × {x : X // R x x} | xy.2 ∈ C} :=
        hC.preimage continuous_snd
      have h2 : IsClosed {xy : {x : X // R x x} × {x : X // R x x} | R xy.1.val xy.2.val} :=
        hR_cl.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      have h3 : IsClosed {xy : {x : X // R x x} × {x : X // R x x} | R xy.2.val xy.1.val} :=
        hR_cl.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
      exact h1.inter (h2.inter h3)
    exact (hS_cl.isCompact.image continuous_fst).isClosed
  have hT2 : T2Space P := by
    refine ⟨fun u v huv => ?_⟩
    have hcl_u : IsClosed (f ⁻¹' {u}) := by
      obtain ⟨x, rfl⟩ := hf_surj u
      have : IsClosed ({f x} : Set P) := by
        simpa [Set.image_singleton] using h_closed_map {x} isClosed_singleton
      exact this.preimage hf_cont
    have hcl_v : IsClosed (f ⁻¹' {v}) := by
      obtain ⟨y, rfl⟩ := hf_surj v
      have : IsClosed ({f y} : Set P) := by
        simpa [Set.image_singleton] using h_closed_map {y} isClosed_singleton
      exact this.preimage hf_cont
    have hdisj : Disjoint (f ⁻¹' {u}) (f ⁻¹' {v}) := by
      rw [Set.disjoint_left]
      intro x hxu hxv
      exact huv (hxu.symm.trans hxv)
    obtain ⟨U', V', hU'_op, hV'_op, hsubU, hsubV, hUV_disj⟩ :=
      normal_separation hcl_u hcl_v hdisj
    refine ⟨(f '' U'ᶜ)ᶜ, (f '' V'ᶜ)ᶜ,
      (h_closed_map U'ᶜ hU'_op.isClosed_compl).isOpen_compl,
      (h_closed_map V'ᶜ hV'_op.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨x, hxU', hfx⟩
      exact hxU' (hsubU hfx)
    · rintro ⟨x, hxV', hfx⟩
      exact hxV' (hsubV hfx)
    · rw [Set.disjoint_left]
      intro w hwU hwV
      obtain ⟨x, rfl⟩ := hf_surj w
      have hxU' : x ∈ U' := by
        by_contra h
        exact hwU ⟨x, h, rfl⟩
      have hxV' : x ∈ V' := by
        by_contra h
        exact hwV ⟨x, h, rfl⟩
      exact Set.disjoint_left.mp hUV_disj hxU' hxV'
  have : T2Space P := hT2
  have h_ord_cl : IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
    have heq : {uv : P × P | uv.1 ≤ uv.2} =
        Prod.map f f '' {xy : {x : X // R x x} × {x : X // R x x} | R xy.1.val xy.2.val} := by
      ext ⟨u, v⟩
      simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · intro huv
        obtain ⟨x, rfl⟩ := hf_surj u
        obtain ⟨y, rfl⟩ := hf_surj v
        exact ⟨x, y, (hf_ord x y).mpr huv, rfl, rfl⟩
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact (hf_ord x y).mp hxy
    rw [heq]
    have hR_D : IsClosed {xy : {x : X // R x x} × {x : X // R x x} | R xy.1.val xy.2.val} :=
      hR_cl.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (hR_D.isCompact.image (hf_cont.prodMap hf_cont)).isClosed
  exact ⟨D, inferInstance, hD_cl, hT2, h_ord_cl, f, hf_cont, hf_surj⟩

private lemma quotient_backward
    {X P : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P]
    (D : Set X) (t : TopologicalSpace P)
    (hD_cl : IsClosed D)
    (hord_cl : @IsClosed (P × P) (@instTopologicalSpaceProd P P t t) {uv : P × P | uv.1 ≤ uv.2})
    (f : D → P) (hf_cont : @Continuous D P inferInstance t f)
    (hf_surj : Function.Surjective f) :
    ∃ R : X → X → Prop, IsClosed {xy : X × X | R xy.1 xy.2} ∧ Transitive R ∧
      ∃ g : {x : X // R x x} → P, Function.Surjective g ∧
        ∀ x y, R x.val y.val ↔ g x ≤ g y := by
  letI : TopologicalSpace P := t
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_cl.isCompact
  let R : X → X → Prop := fun x y => ∃ hx : x ∈ D, ∃ hy : y ∈ D, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
  have hR_cl : IsClosed {xy : X × X | R xy.1 xy.2} := by
    have heq : {xy : X × X | R xy.1 xy.2} =
        Prod.map Subtype.val Subtype.val '' {xy : D × D | f xy.1 ≤ f xy.2} := by
      ext ⟨x, y⟩
      simp only [R, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy, hle⟩
        exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hle, rfl, rfl⟩
      · rintro ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hle, rfl, rfl⟩
        exact ⟨hx', hy', hle⟩
    rw [heq]
    have hpre : IsClosed {xy : D × D | f xy.1 ≤ f xy.2} :=
      hord_cl.preimage (hf_cont.prodMap hf_cont)
    exact (hpre.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
  have hR_tr : Transitive R := by
    rintro x y z ⟨hx, hy, hxy⟩ ⟨hy', hz, hyz⟩
    exact ⟨hx, hz, le_trans hxy hyz⟩
  let g : {x : X // R x x} → P := fun x => f ⟨x.val, x.property.1⟩
  refine ⟨R, hR_cl, hR_tr, g, ?_, ?_⟩
  · intro p
    obtain ⟨⟨x, hx⟩, rfl⟩ := hf_surj p
    exact ⟨⟨x, hx, hx, le_rfl⟩, rfl⟩
  · intro x y
    constructor
    · rintro ⟨hx, hy, hle⟩
      exact hle
    · intro hle
      exact ⟨x.property.1, y.property.1, hle⟩

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR_cl, _, f, hf_surj, hf_ord⟩
    exact quotient_forward R hR_cl f hf_surj hf_ord
  · rintro ⟨D, t, hD_cl, _, hord_cl, f, hf_cont, hf_surj⟩
    exact quotient_backward D t hD_cl hord_cl f hf_cont hf_surj
