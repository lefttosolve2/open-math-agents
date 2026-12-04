import OMAStatements.S_mo_236468

open Filter Set Topology TopologicalSpace OMA.S_mo_236468

namespace OMA.MO236468

theorem compact_coverComplete (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    CoverComplete X := by
  refine ⟨⟨fun _ => {univ}, ?_, ?_, ?_, ⊤, ?_, ?_⟩⟩
  · intro n s hs
    have hEq : s = univ := by simpa using hs
    subst s
    exact isOpen_univ
  · intro n x
    exact ⟨univ, rfl, mem_univ x⟩
  · intro F hF _
    obtain ⟨x, _, hx⟩ := @isCompact_univ X _ _ F hF (by simp)
    exact ⟨x, hx⟩
  · simp [UniformSpace.toTopologicalSpace_top]
  · intro F _ n
    exact ⟨univ, rfl, univ_mem⟩

theorem complete_uniformity (X : Type*) [t : TopologicalSpace X]
    (h : CoverComplete X) (v : UniformSpace X) (hv : v.toTopologicalSpace = t) :
    ∃ w : UniformSpace X, w.toTopologicalSpace = t ∧ @CompleteSpace X w := by
  obtain ⟨h⟩ := h
  let w := v ⊓ h.witness
  have hw : w.toTopologicalSpace = t := by
    change v.toTopologicalSpace ⊓ h.witness.toTopologicalSpace = t
    rw [hv, inf_eq_left.mpr h.coarser]
  refine ⟨w, hw, ⟨fun {F} hF => ?_⟩⟩
  obtain ⟨x, hx⟩ := h.cluster F hF.1 (h.cauchy_small F (hF.mono_uniformSpace inf_le_right))
  refine ⟨x, @le_nhds_of_cauchy_adhp X w F x hF ?_⟩
  rwa [hw]

theorem gdelta_range {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [T2Space K] (e : X → K) (he : IsDenseEmbedding e) (h : CoverComplete X) :
    IsGδ (range e) := by
  classical
  obtain ⟨h⟩ := h
  let U (n : ℕ) : Set K := ⋃ (V : {V : Set K // IsOpen V ∧ e ⁻¹' V ∈ h.covers n}), V.1
  have hU (n : ℕ) : IsOpen (U n) := isOpen_iUnion (fun V => V.2.1)
  have hEq : range e = ⋂ n, U n := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_iInter.2 fun n => ?_
      obtain ⟨s, hs, hx⟩ := h.covers_point n x
      obtain ⟨V, hV, hpre⟩ := he.isEmbedding.isInducing.isOpen_iff.1 (h.open_member n s hs)
      exact mem_iUnion.2 ⟨⟨V, hV, hpre ▸ hs⟩, hpre ▸ hx⟩
    · intro hy
      have hF : (comap e (𝓝 y)).NeBot := he.isDenseInducing.comap_nhds_neBot y
      have hs (n : ℕ) : ∃ s ∈ h.covers n, s ∈ comap e (𝓝 y) := by
        obtain ⟨V, hyV⟩ := mem_iUnion.1 (mem_iInter.1 hy n)
        exact ⟨e ⁻¹' V.1, V.2.2, preimage_mem_comap (V.2.1.mem_nhds hyV)⟩
      obtain ⟨x, hx⟩ := h.cluster _ hF hs
      have hx' : ClusterPt (e x) (map e (comap e (𝓝 y))) :=
        he.continuous.continuousAt.mapClusterPt hx
      have hxy : e x = y := by
        exact eq_of_nhds_neBot (hx'.mono map_comap_le).neBot
      exact ⟨x, hxy⟩
  rw [hEq]
  exact IsGδ.iInter_of_isOpen hU

end OMA.MO236468

open OMA.MO236468

theorem OMA.solution : type_of% @OMA.S_mo_236468.main := by
  intro X inst
  refine ⟨fun _ => compact_coverComplete X, ?_, ?_⟩
  · intro h _
    obtain ⟨v, hv⟩ := CompletelyRegularSpace.exists_uniformSpace (X := X)
    exact complete_uniformity X h v hv
  · intro h _
    exact gdelta_range _ isDenseEmbedding_stoneCechUnit h

