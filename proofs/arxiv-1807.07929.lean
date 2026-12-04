import OMAStatements.S_arxiv_1807_07929

open Set Topology
open scoped Pointwise

namespace OMA

lemma exists_compact_coset_representatives {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Γ : Subgroup G)
    [CompactSpace (G ⧸ Γ)] : ∃ C : Set G, IsCompact C ∧ C * (Γ : Set G) = univ := by
  choose K hK hKn using fun g : G => exists_compact_mem_nhds g
  let q : G → G ⧸ Γ := QuotientGroup.mk
  have hcover : (univ : Set (G ⧸ Γ)) ⊆ ⋃ g, q '' interior (K g) := by
    intro z _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact mem_iUnion.mpr ⟨g, g, mem_interior_iff_mem_nhds.mpr (hKn g), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun g => q '' interior (K g))
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) hcover
  let C : Set G := ⋃ g ∈ s, K g
  have hq : q '' C = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨g, hg⟩ := mem_iUnion.mp (hs (mem_univ z))
    obtain ⟨hgs, c, hc, rfl⟩ := mem_iUnion.mp hg
    exact ⟨c, mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hgs, interior_subset hc⟩⟩, rfl⟩
  refine ⟨C, s.isCompact_biUnion fun g _ => hK g, ?_⟩
  rw [← QuotientGroup.preimage_image_mk_eq_mul Γ C]
  change q ⁻¹' (q '' C) = univ
  rw [hq, preimage_univ]

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  intro G _ _ _ _ _ Γ _ _ u
  obtain ⟨C, hC, hcover⟩ := OMA.exists_compact_coset_representatives Γ
  let orbit : Set G := ((↑) : Γ → G) '' conjugatesOf u
  have horbit : IsClosed orbit :=
    (Subgroup.isClosed_of_discrete (H := Γ)).isClosedMap_subtype_val _ (isClosed_discrete _)
  let inverseConjugation : C × G → G := fun p => (p.1 : G)⁻¹ * p.2 * (p.1 : G)
  have hc : Continuous (fun p : C × G => (p.1 : G)) :=
    continuous_subtype_val.comp continuous_fst
  have hcontinuous : Continuous inverseConjugation := (hc.inv.mul continuous_snd).mul hc
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hclosed : IsClosed (Prod.snd '' (inverseConjugation ⁻¹' orbit)) :=
    isClosedMap_snd_of_compactSpace _ (horbit.preimage hcontinuous)
  convert hclosed using 1
  ext x
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hx
    have hmem : g ∈ C * (Γ : Set G) := hcover.symm ▸ mem_univ g
    obtain ⟨c, hcC, γ, hγ, rfl⟩ := Set.mem_mul.mp hmem
    refine ⟨(⟨c, hcC⟩, x), ?_, rfl⟩
    change c⁻¹ * x * c ∈ orbit
    let δ : Γ := ⟨γ, hγ⟩
    refine ⟨δ * u * δ⁻¹, isConj_iff.mpr ⟨δ, rfl⟩, ?_⟩
    change γ * (u : G) * γ⁻¹ = c⁻¹ * x * c
    rw [← hg]
    group
  · rintro ⟨⟨c, y⟩, hy, rfl⟩
    obtain ⟨v, hv, hvy⟩ := hy
    obtain ⟨δ, hδ⟩ := isConj_iff.mp hv
    refine isConj_iff.mpr ⟨(c : G) * (δ : G), ?_⟩
    change (v : G) = (c : G)⁻¹ * y * (c : G) at hvy
    have hδG : (δ : G) * (u : G) * (δ : G)⁻¹ = (v : G) :=
      congrArg (fun a : Γ => (a : G)) hδ
    calc
      ((c : G) * (δ : G)) * (u : G) * ((c : G) * (δ : G))⁻¹ =
          (c : G) * ((δ : G) * (u : G) * (δ : G)⁻¹) * (c : G)⁻¹ := by group
      _ = y := by
        rw [hδG, hvy]
        group
