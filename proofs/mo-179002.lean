import OMAStatements.S_mo_179002
import Mathlib

namespace OMA.X_mo_179002

open Set Filter Topology TopologicalSpace
open scoped OnePoint

universe u v

lemma isolates {X : Type u} [TopologicalSpace X] {A : Set X} {x : X}
    (h : ¬ AccPt x (𝓟 A)) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ A, y = x := by
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.mp hV
  exact ⟨U, hU, hx, fun y hy => h y ⟨hUV hy.1, hy.2⟩⟩

lemma clopen_compacts {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    [ParacompactSpace X] (hX : IsTopologicalBasis {s : Set X | IsClopen s})
    (D : Set X) (hD : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ D, y = x) :
    ∃ K : D → Set X, (∀ d, IsClopen (K d) ∧ IsCompact (K d) ∧ (d : X) ∈ K d) ∧ LocallyFinite K := by
  classical
  choose U ho hx hs using hD
  have hc : IsClosed D := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hxd => mem_of_superset ((ho x).mem_nhds (hx x)) ?_
    intro y hy hyD
    exact hxd (hs x y ⟨hy, hyD⟩ ▸ hyD)
  obtain ⟨V, hVo, hVcov, hVfin, hVsub⟩ :=
    precise_refinement_set hc (fun d : D => U d) (fun d => ho d)
      (fun x hxD => mem_iUnion.mpr ⟨⟨x, hxD⟩, hx x⟩)
  have hself (d : D) : (d : X) ∈ V d := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov d.property)
    have he : d = i := Subtype.ext (hs i d ⟨hVsub i hi, d.property⟩)
    simpa only [he] using hi
  have hK (d : D) : ∃ K : Set X, IsClopen K ∧ IsCompact K ∧ (d : X) ∈ K ∧ K ⊆ V d := by
    obtain ⟨C, hC, hdC, hCV⟩ := exists_compact_subset (hVo d) (hself d)
    obtain ⟨K, hK, hdK, hKC⟩ := hX.exists_subset_of_mem_open hdC isOpen_interior
    exact ⟨K, hK, hC.of_isClosed_subset hK.1 (hKC.trans interior_subset), hdK,
      (hKC.trans interior_subset).trans hCV⟩
  choose K hKo hKc hKd hKV using hK
  exact ⟨K, fun d => ⟨hKo d, hKc d, hKd d⟩, hVfin.subset hKV⟩

lemma sub_basis {X : Type u} [TopologicalSpace X] (h : IsTopologicalBasis {s : Set X | IsClopen s})
    (U : Set X) : IsTopologicalBasis {s : Set U | IsClopen s} := by
  apply (h.isInducing (f := (Subtype.val : U → X)) IsInducing.subtypeVal).isTopologicalBasis_of_exists_subset
  · exact fun _ hs => hs.2
  · rintro _ ⟨s, hs, rfl⟩ x hx
    exact ⟨_, hs.preimage continuous_subtype_val, hx, Subset.rfl⟩

section OnePoint

variable {Z : Type u} [TopologicalSpace Z] {ι : Type v}

def tail (G : ι → Set Z) (s : Finset ι) : Set (OnePoint Z) :=
  (((↑) : Z → OnePoint Z) '' (⋃ i ∈ s, G i))ᶜ

lemma clopen_tail (G : ι → Set Z) (ho : ∀ i, IsClopen (G i))
    (hc : ∀ i, IsCompact (G i)) (s : Finset ι) : IsClopen (tail G s) := by
  refine ⟨(OnePoint.isOpen_image_coe.mpr (isOpen_biUnion fun i _ => (ho i).2)).isClosed_compl, ?_⟩
  apply OnePoint.isOpen_compl_image_coe.mpr
  exact ⟨s.finite_toSet.isClosed_biUnion fun i _ => (ho i).1,
    s.finite_toSet.isCompact_biUnion fun i _ => hc i⟩

lemma tail_basis (G : ι → Set Z) (ho : ∀ i, IsClopen (G i))
    (hcov : ⋃ i, G i = univ) (U : Set (OnePoint Z)) (hU : IsOpen U) (hp : (∞ : OnePoint Z) ∈ U) :
    ∃ s : Finset ι, (∞ : OnePoint Z) ∈ tail G s ∧ tail G s ⊆ U := by
  let K : Set Z := (((↑) : Z → OnePoint Z) ⁻¹' U)ᶜ
  have hK : IsCompact K := ((OnePoint.isOpen_iff_of_mem hp).mp hU).2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover G (fun i => (ho i).2) (by rw [hcov]; exact subset_univ _)
  refine ⟨s, OnePoint.infty_notMem_image_coe, ?_⟩
  intro z hz
  cases z with
  | infty => exact hp
  | coe x =>
    by_contra hx
    exact hz ⟨x, hs hx, rfl⟩

lemma onepoint_secondCountable [Countable ι] [SecondCountableTopology Z]
    (G : ι → Set Z) (ho : ∀ i, IsClopen (G i))
    (hc : ∀ i, IsCompact (G i)) (hcov : ⋃ i, G i = univ) :
    SecondCountableTopology (OnePoint Z) := by
  let M : Set (Set (OnePoint Z)) := (image ((↑) : Z → OnePoint Z)) '' countableBasis Z ∪ range (tail G)
  apply IsTopologicalBasis.secondCountableTopology (b := M)
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨s, hs, rfl⟩ | ⟨s, rfl⟩)
      · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis Z).isOpen hs)
      · exact (clopen_tail G ho hc s).2
    · intro z U hz hU
      cases z with
      | infty =>
        obtain ⟨s, hp, hs⟩ := tail_basis G ho hcov U hU hz
        exact ⟨tail G s, Or.inr (mem_range_self _), hp, hs⟩
      | coe x =>
        obtain ⟨s, hs, hx, hsub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz
          (hU.preimage OnePoint.continuous_coe)
        exact ⟨_, Or.inl ⟨s, hs, rfl⟩, ⟨x, hx, rfl⟩, image_subset_iff.mpr hsub⟩
  · exact ((countable_countableBasis Z).image _).union (countable_range _)

lemma onepoint_clopen (G : ι → Set Z) (ho : ∀ i, IsClopen (G i))
    (hc : ∀ i, IsCompact (G i)) (hcov : ⋃ i, G i = univ) (hZ : IsTopologicalBasis {s : Set Z | IsClopen s}) :
    IsTopologicalBasis {s : Set (OnePoint Z) | IsClopen s} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.2) ?_
  intro z U hz hU
  cases z with
  | infty =>
    obtain ⟨s, hp, hs⟩ := tail_basis G ho hcov U hU hz
    exact ⟨_, clopen_tail G ho hc s, hp, hs⟩
  | coe x =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨s, hsc, hx, hs⟩ := hZ.exists_subset_of_mem_open
      (show x ∈ G i ∩ (((↑) : Z → OnePoint Z) ⁻¹' U) from ⟨hi, hz⟩)
      ((ho i).2.inter (hU.preimage OnePoint.continuous_coe))
    have hsk := (hc i).of_isClosed_subset hsc.1 (hs.trans inter_subset_left)
    refine ⟨((↑) : Z → OnePoint Z) '' s, ?_, ⟨x, hx, rfl⟩,
      image_subset_iff.mpr (hs.trans inter_subset_right)⟩
    exact ⟨isOpen_compl_iff.mp (OnePoint.isOpen_compl_image_coe.mpr ⟨hsc.1, hsk⟩),
      OnePoint.isOpen_image_coe.mpr hsc.2⟩

end OnePoint

noncomputable def splitClopen {X : Type u} [TopologicalSpace X] (U : Set X) (hU : IsClopen U) :
    U ⊕ (Uᶜ : Set X) ≃ₜ X := by
  classical
  exact (Equiv.Set.sumCompl U).toHomeomorphOfContinuousOpen
    (continuous_subtype_val.sumElim continuous_subtype_val)
    (isOpenMap_sum.mpr ⟨hU.2.isOpenMap_subtype_val, hU.1.isOpen_compl.isOpenMap_subtype_val⟩)

lemma clopen_sum {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (hP : IsTopologicalBasis {s : Set P | IsClopen s})
    (hQ : IsTopologicalBasis {s : Set Q | IsClopen s}) :
    IsTopologicalBasis {s : Set (P ⊕ Q) | IsClopen s} := by
  apply (hP.sum hQ).isTopologicalBasis_of_exists_subset
  · exact fun _ hs => hs.2
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) x hx
    · exact ⟨_, ⟨isClosedMap_inl s hs.1, isOpenMap_inl s hs.2⟩, hx, Subset.rfl⟩
    · exact ⟨_, ⟨isClosedMap_inr s hs.1, isOpenMap_inr s hs.2⟩, hx, Subset.rfl⟩

lemma locallyCompact_sum {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    [LocallyCompactSpace P] [LocallyCompactSpace Q] : LocallyCompactSpace (P ⊕ Q) := by
  constructor
  intro x U hU
  cases x with
  | inl p =>
    rw [nhds_inl, Filter.mem_map] at hU
    obtain ⟨K, hK, hKU, hc⟩ := LocallyCompactSpace.local_compact_nhds p _ hU
    refine ⟨Sum.inl '' K, ?_, image_subset_iff.mpr hKU, hc.image continuous_inl⟩
    rw [nhds_inl, Filter.mem_map, preimage_image_eq _ Sum.inl_injective]
    exact hK
  | inr q =>
    rw [nhds_inr, Filter.mem_map] at hU
    obtain ⟨K, hK, hKU, hc⟩ := LocallyCompactSpace.local_compact_nhds q _ hU
    refine ⟨Sum.inr '' K, ?_, image_subset_iff.mpr hKU, hc.image continuous_inr⟩
    rw [nhds_inr, Filter.mem_map, preimage_image_eq _ Sum.inr_injective]
    exact hK

lemma sum_metrizable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    [MetrizableSpace P] [MetrizableSpace Q] : MetrizableSpace (P ⊕ Q) := by
  letI : MetricSpace P := metrizableSpaceMetric P
  letI : MetricSpace Q := metrizableSpaceMetric Q
  letI : MetricSpace (P ⊕ Q) := Metric.metricSpaceSum
  infer_instance

end OMA.X_mo_179002

open OMA.X_mo_179002 Set Filter Topology TopologicalSpace
open scoped OnePoint

theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  classical
  intro X _ _ _ hX A B hAi hAc hBi hBc hA hB
  letI : MetricSpace X := metrizableSpaceMetric X
  let D := A ∪ B
  letI : Countable D := (hAc.union hBc).to_subtype
  have hD (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U ∩ D, y = x := by
    obtain ⟨U, hU, hxU, hUA⟩ := isolates (hA x)
    obtain ⟨V, hV, hxV, hVB⟩ := isolates (hB x)
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    rintro y ⟨⟨hyU, hyV⟩, hy | hy⟩
    · exact hUA y ⟨hyU, hy⟩
    · exact hVB y ⟨hyV, hy⟩
  obtain ⟨K, hK, hKfin⟩ := clopen_compacts hX D hD
  let U := ⋃ d, K d
  have hU : IsClopen U := ⟨hKfin.isClosed_iUnion fun d => (hK d).1.1,
    isOpen_iUnion fun d => (hK d).1.2⟩
  have hDU : D ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hK ⟨x, hx⟩).2.2⟩
  let G (d : D) : Set U := Subtype.val ⁻¹' K d
  have hGo (d : D) : IsClopen (G d) := (hK d).1.preimage continuous_subtype_val
  have hGc (d : D) : IsCompact (G d) := by
    apply Subtype.isCompact_iff.mpr
    rw [show Subtype.val '' G d = K d from by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨⟨x, mem_iUnion.mpr ⟨d, hx⟩⟩, hx, rfl⟩⟩]
    exact (hK d).2.1
  have hGcov : ⋃ d, G d = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => by simpa only [G, mem_iUnion, mem_preimage] using
      (mem_iUnion.mp x.property)⟩
  letI : ∀ d : D, CompactSpace (G d) := fun d => isCompact_iff_compactSpace.mp (hGc d)
  letI : SecondCountableTopology U :=
    secondCountableTopology_of_countable_cover (fun d => (hGo d).2) hGcov
  letI : LocallyCompactSpace U := hU.2.locallyCompactSpace
  letI : LocallyCompactSpace (Uᶜ : Set X) := hU.1.isOpen_compl.locallyCompactSpace
  letI : SecondCountableTopology (OnePoint U) := onepoint_secondCountable G hGo hGc hGcov
  let Y := OnePoint U ⊕ (Uᶜ : Set X)
  let j : U ⊕ (Uᶜ : Set X) → Y := Sum.map ((↑) : U → OnePoint U) id
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuous_inl.comp OnePoint.continuous_coe).sumElim continuous_inr
    · exact Sum.map_injective.mpr ⟨OnePoint.coe_injective, Function.injective_id⟩
    · exact isOpenMap_sum.mpr ⟨isOpenMap_inl.comp OnePoint.isOpenMap_coe, isOpenMap_inr⟩
  let φ := splitClopen U hU
  let e : X → Y := j ∘ φ.symm
  have he : IsEmbedding e := hj.isEmbedding.comp φ.symm.isEmbedding
  let p : Y := Sum.inl (∞ : OnePoint U)
  have hr : (range e)ᶜ = {p} := by
    rw [show range e = range j from by exact φ.symm.surjective.range_comp j]
    ext y
    constructor
    · intro hy
      cases y with
      | inr x => exact (hy ⟨Sum.inr x, rfl⟩).elim
      | inl x =>
        cases x with
        | infty => exact mem_singleton p
        | coe a => exact (hy ⟨Sum.inl a, rfl⟩).elim
    · intro hy
      rw [mem_singleton_iff.mp hy]
      rintro ⟨x, hx⟩
      cases x with
      | inl a => exact OnePoint.coe_ne_infty a (Sum.inl.inj hx)
      | inr a => exact Sum.inr_ne_inl hx
  have hacc (S : Set X) (hS : S.Infinite) (hSD : S ⊆ D) : AccPt p (𝓟 (e '' S)) := by
    apply accPt_iff_nhds.mpr
    intro N hN
    have hN' : Sum.inl ⁻¹' N ∈ 𝓝 (∞ : OnePoint U) := continuous_inl.continuousAt hN
    obtain ⟨C, ⟨hCc, hC⟩, hCN⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hN'
    let F := {d : D | (K d ∩ (Subtype.val '' C : Set X)).Nonempty}
    have hF : F.Finite := hKfin.finite_nonempty_inter_compact (hC.image continuous_subtype_val)
    obtain ⟨x, hxS, hxF⟩ := hS.exists_notMem_finite (hF.image Subtype.val)
    let d : D := ⟨x, hSD hxS⟩
    let a : U := ⟨x, hDU d.property⟩
    have ha : a ∉ C := by
      intro ha
      exact hxF ⟨d, ⟨x, (hK d).2.2, ⟨a, ha, rfl⟩⟩, rfl⟩
    have hex : e x = Sum.inl (a : OnePoint U) := by
      change j (φ.symm x) = _
      have hp : φ (Sum.inl a) = x := by
        change (Equiv.Set.sumCompl U) (Sum.inl a) = x
        rw [Equiv.Set.sumCompl_apply_inl]
      rw [← hp, φ.symm_apply_apply]
      rfl
    refine ⟨e x, ⟨?_, ⟨x, hxS, rfl⟩⟩, ?_⟩
    · rw [hex]
      exact hCN (Or.inl ⟨a, ha, rfl⟩)
    · rw [hex]
      exact fun h => OnePoint.coe_ne_infty a (Sum.inl.inj h)
  letI : MetrizableSpace Y := sum_metrizable
  refine ⟨Y, inferInstance, e, he, ?_, ?_, ?_, locallyCompact_sum, inferInstance, ?_, ?_⟩
  · rw [hr]; exact countable_singleton _
  · rw [hr]; exact singleton_nonempty _
  · rw [hr]
    intro y hy
    have hy' : y = p := by
      obtain ⟨z, ⟨_, hz⟩, hzy⟩ := accPt_iff_nhds.mp hy univ univ_mem
      by_contra h
      obtain ⟨w, ⟨hw, hw'⟩, _⟩ := accPt_iff_nhds.mp hy {p}ᶜ (isOpen_compl_singleton.mem_nhds h)
      exact hw hw'
    subst y
    obtain ⟨z, ⟨_, hz⟩, hzp⟩ := accPt_iff_nhds.mp hy univ univ_mem
    exact hzp hz
  · exact clopen_sum (onepoint_clopen G hGo hGc hGcov (sub_basis hX U)) (sub_basis hX Uᶜ)
  · intro y hy
    rw [hr] at hy
    have heq : y = p := hy
    subst y
    exact ⟨hacc A hAi subset_union_left, hacc B hBi subset_union_right⟩
