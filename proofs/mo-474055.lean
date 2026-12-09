import OMAStatements.S_mo_474055

open Set Filter Topology

private lemma t2c {D P : Type*} [TopologicalSpace D] [CompactSpace D]
    [T2Space D] (f : D → P) (hf : Function.Surjective f)
    (hE : IsClosed {xy : D × D | f xy.1 = f xy.2}) :
    @T2Space P (TopologicalSpace.coinduced f inferInstance) := by
  letI : TopologicalSpace P := .coinduced f inferInstance
  have hF : ∀ F : Set D, IsClosed F → IsOpen (f '' F)ᶜ := fun F hF => by
    rw [isOpen_coinduced, preimage_compl, isOpen_compl_iff]
    convert ((hE.inter (isClosed_univ.prod hF)).isCompact.image continuous_fst).isClosed using 1
    ext x
    simp [and_comm, eq_comm]
  rw [t2Space_iff]
  intro u v huv
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨y, rfl⟩ := hf v
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := normal_separation
    (hE.preimage (continuous_id.prodMk continuous_const) : IsClosed (f ⁻¹' {f x}))
    (hE.preimage (continuous_id.prodMk continuous_const) : IsClosed (f ⁻¹' {f y}))
    ((disjoint_singleton.2 huv).preimage f)
  refine ⟨_, _, hF _ hU.isClosed_compl, hF _ hV.isClosed_compl, fun ⟨z, h, e⟩ => h (hxU e),
    fun ⟨z, h, e⟩ => h (hyV e), ?_⟩
  rw [Set.disjoint_iff]
  rintro p ⟨h1, h2⟩
  obtain ⟨z, rfl⟩ := hf p
  exact hd.le_bot ⟨not_not.1 fun h => h1 ⟨z, h, rfl⟩, not_not.1 fun h => h2 ⟨z, h, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR, -, f, hs, hf⟩
    have hD : IsClosed {x | R x x} := hR.preimage (continuous_id.prodMk continuous_id)
    haveI : CompactSpace {x // R x x} := isCompact_iff_compactSpace.1 hD.isCompact
    have hA : IsClosed (Prod.map f f ⁻¹' {uv : P × P | uv.1 ≤ uv.2}) := by
      convert hR.preimage (continuous_subtype_val.prodMap continuous_subtype_val) using 1
      ext ⟨x, y⟩
      exact (hf x y).symm
    have hT := t2c f hs (by
      convert hA.inter (hA.preimage continuous_swap) using 1
      ext ⟨x, y⟩
      simp [le_antisymm_iff])
    letI := TopologicalSpace.coinduced f inferInstance
    haveI := hT
    refine ⟨{x | R x x}, _, hD, hT, ?_, f, continuous_coinduced_rng, hs⟩
    rw [← (hs.prodMap hs).image_preimage {uv : P × P | uv.1 ≤ uv.2}]
    exact (hA.isCompact.image (continuous_coinduced_rng.prodMap continuous_coinduced_rng)).isClosed
  · rintro ⟨D, t, hD, -, hO, f, hc, hs⟩
    letI := t
    haveI : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
    refine ⟨fun x y => ∃ hx : x ∈ D, ∃ hy : y ∈ D, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩, ?_,
      fun x y z ⟨hx, _, h⟩ ⟨_, hz, h'⟩ => ⟨hx, hz, h.trans h'⟩, fun x => f ⟨x.1, x.2.1⟩,
      fun p => ?_, fun x y => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2.1, y.2.1, h⟩⟩⟩
    · convert ((hO.preimage (hc.prodMap hc)).isCompact.image
        (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed using 1
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩
      · rintro ⟨⟨⟨_, hx⟩, ⟨_, hy⟩⟩, h, ⟨⟩⟩
        exact ⟨hx, hy, h⟩
    · obtain ⟨⟨x, hx⟩, e⟩ := hs p
      exact ⟨⟨x, hx, hx, le_rfl⟩, e⟩
