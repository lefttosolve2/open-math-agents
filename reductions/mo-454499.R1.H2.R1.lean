import OMAReductions.R_mo_454499_R1

-- Reduction mo-454499.R1.H2.R1 of step mo-454499.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_454499_R1_H2_R1

open Set Filter Topology TopologicalSpace

private theorem restrict_cover {X : Type} [TopologicalSpace X] (Z : Set X)
    {U : ℕ → Set X} (hmono : Monotone U) (ho : ∀ n, IsOpen (U n))
    (hm : ∀ n, MetrizableSpace (U n)) (hu : (⋃ n, U n) = univ) :
    Monotone (fun n ↦ Subtype.val ⁻¹' U n : ℕ → Set Z) ∧
      (∀ n, IsOpen (Subtype.val ⁻¹' U n : Set Z)) ∧
      (∀ n, MetrizableSpace (Subtype.val ⁻¹' U n : Set Z)) ∧
      (⋃ n, (Subtype.val ⁻¹' U n : Set Z)) = univ := by
  refine ⟨fun i j hij ↦ preimage_mono (hmono hij),
    fun n ↦ (ho n).preimage continuous_subtype_val, ?_, ?_⟩
  · intro n
    let : MetrizableSpace (U n) := hm n
    exact ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict
      (U n) (fun (x : (Subtype.val ⁻¹' U n : Set Z)) ↦ x.property)).metrizableSpace
  · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hu x.val
    exact ⟨n, hn⟩

private theorem isClosed_frontiers {X : Type} [TopologicalSpace X] {U : ℕ → Set X}
    (hmono : Monotone U) (ho : ∀ n, IsOpen (U n)) (hu : (⋃ n, U n) = univ) :
    IsClosed (⋃ n, frontier (U n)) := by
  have hfinite : LocallyFinite (fun n ↦ frontier (U n)) := by
    intro x
    obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.mp hu x
    refine ⟨U m, (ho m).mem_nhds hm, (finite_lt_nat m).subset ?_⟩
    rintro n ⟨y, hy, hym⟩
    change n < m
    by_contra hmn
    exact hy.2 ((ho n).interior_eq.symm ▸ hmono (Nat.le_of_not_gt hmn) hym)
  exact hfinite.isClosed_iUnion fun _ ↦ isClosed_frontier

private theorem locallyCompact_of_closed {X : Type} [TopologicalSpace X] [T2Space X]
    {R : Set X} (hR : IsClosed R)
    (hcompact : ∀ x ∈ R, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x) :
    LocallyCompactSpace R := by
  let : WeaklyLocallyCompactSpace R := ⟨fun x ↦ by
    obtain ⟨K, hc, hn⟩ := hcompact x x.property
    refine ⟨Subtype.val ⁻¹' K, ?_, continuous_subtype_val.continuousAt.preimage_mem_nhds hn⟩
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    exact hc.inter_right hR⟩
  infer_instance

private theorem closed_image_cover {X : Type} [TopologicalSpace X]
    {R : Set X} (hR : IsClosed R) {U D : ℕ → Set X} {C : ℕ → Set R}
    (hD : ∀ n, IsClosed (D n)) (hDU : ∀ n, D n ⊆ U n)
    (hC : ∀ n, IsClosed (C n)) (hCU : ∀ n, C n ⊆ Subtype.val ⁻¹' U n)
    (hcover : ∀ x : X, x ∈ R ∨ x ∈ ⋃ n, D n) (hCu : (⋃ n, C n) = univ) :
    ∃ E : ℕ → Set X, (∀ n, IsClosed (E n)) ∧ (∀ n, E n ⊆ U n) ∧
      (⋃ n, E n) = univ := by
  refine ⟨fun n ↦ D n ∪ Subtype.val '' C n, fun n ↦ (hD n).union
    (hR.isClosedEmbedding_subtypeVal.isClosedMap _ (hC n)), ?_, ?_⟩
  · intro n x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hDU n hx
    · exact hCU n hy
  · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    rcases hcover x with hx | hx
    · obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hCu ⟨x, hx⟩
      exact ⟨n, Or.inr ⟨⟨x, hx⟩, hn, rfl⟩⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩

/-- Closed exhaustion for normal locally compact spaces with an increasing
open metrizable cover. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [LocallyCompactSpace X]
    (U : ℕ → Set X), Monotone U → (∀ n, IsOpen (U n)) →
    (∀ n, MetrizableSpace (U n)) → (⋃ n, U n) = univ →
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ (∀ n, C n ⊆ U n) ∧
      (⋃ n, C n) = univ

/-- In the closed union of the stage frontiers, cover just the points without
a compact neighborhood by closed pieces inside the stages. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] (U : ℕ → Set X),
    Monotone U → (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ →
    let B := ⋃ n, frontier (U n)
    ∃ C : ℕ → Set B, (∀ n, IsClosed (C n)) ∧
      (∀ n, C n ⊆ Subtype.val ⁻¹' U n) ∧
      ∀ x : B, (¬ ∃ K : Set B, IsCompact K ∧ K ∈ 𝓝 x) → x ∈ ⋃ n, C n

theorem main : H1 → H2 → OMA.R_mo_454499_R1.H2 := by
  classical
  intro hLocal hBad X _ _ F hanti hFc hFm hFempty
  let U : ℕ → Set X := fun n ↦ (F n)ᶜ
  have hmono : Monotone U := fun i j hij ↦ compl_subset_compl.mpr (hanti hij)
  have ho (n : ℕ) : IsOpen (U n) := (hFc n).isOpen_compl
  have hu : (⋃ n, U n) = univ := by
    change (⋃ n, (F n)ᶜ) = univ
    rw [← compl_iInter, hFempty, compl_empty]
  let B := ⋃ n, frontier (U n)
  have hB : IsClosed B := isClosed_frontiers hmono ho hu
  have hboundary : ∃ C : ℕ → Set B, (∀ n, IsClosed (C n)) ∧
      (∀ n, C n ⊆ Subtype.val ⁻¹' U n) ∧ (⋃ n, C n) = univ := by
    let : T4Space B := hB.isClosedEmbedding_subtypeVal.t4Space
    obtain ⟨hWmono, hWo, hWm, hWu⟩ := restrict_cover B hmono ho hFm hu
    obtain ⟨C, hCc, hCW, hBadC⟩ := hBad X U hmono ho hFm hu
    choose V hVo hCV hVW using fun n ↦ normal_exists_closure_subset (hCc n) (hWo n) (hCW n)
    let R : Set B := (⋃ n, V n)ᶜ
    have hR : IsClosed R := (isOpen_iUnion hVo).isClosed_compl
    let : T4Space R := hR.isClosedEmbedding_subtypeVal.t4Space
    let : LocallyCompactSpace R := locallyCompact_of_closed hR (by
      intro x hx
      by_contra h
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hBadC x h)
      exact hx (mem_iUnion_of_mem n (hCV n hn)))
    obtain ⟨hRmono, hRo, hRm, hRu⟩ := restrict_cover R hWmono hWo hWm hWu
    obtain ⟨E, hEc, hEW, hEu⟩ := hLocal R _ hRmono hRo hRm hRu
    apply closed_image_cover hR (D := fun n ↦ closure (V n)) (fun _ ↦ isClosed_closure)
      hVW hEc hEW ?_ hEu
    intro x
    by_cases hx : x ∈ ⋃ n, V n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion_of_mem n (subset_closure hn))
    · exact Or.inl hx
  obtain ⟨C, hCc, hCU, hCu⟩ := hboundary
  have hclosed (n : ℕ) : IsClosed (Subtype.val '' C n : Set X) :=
    hB.isClosedEmbedding_subtypeVal.isClosedMap _ (hCc n)
  have hsub (n : ℕ) : (Subtype.val '' C n : Set X) ⊆ U n := by
    rintro _ ⟨x, hx, rfl⟩
    exact hCU n hx
  choose V hVo hCV hVU using fun n ↦ normal_exists_closure_subset (hclosed n) (ho n) (hsub n)
  let R : Set X := (⋃ n, V n)ᶜ
  have hR : IsClosed R := (isOpen_iUnion hVo).isClosed_compl
  have hRB : Disjoint R B := disjoint_left.mpr fun x hx hxB ↦ by
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hCu ⟨x, hxB⟩
    exact hx (mem_iUnion_of_mem n (hCV n ⟨⟨x, hxB⟩, hn, rfl⟩))
  let D : ℕ → Set X := fun n ↦ closure (V n) ∪ (R ∩ closure (U n))
  have hDc (n : ℕ) : IsClosed (D n) := isClosed_closure.union (hR.inter isClosed_closure)
  have hDU (n : ℕ) : D n ⊆ U n := by
    rintro x (hx | ⟨hxR, hxU⟩)
    · exact hVU n hx
    · by_contra h
      have hxf : x ∈ frontier (U n) := ⟨hxU, by rwa [(ho n).interior_eq]⟩
      exact disjoint_left.mp hRB hxR (mem_iUnion_of_mem n hxf)
  have hDu : (⋃ n, D n) = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ ⋃ n, V n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl (subset_closure hn)⟩
    · obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hu x
      exact ⟨n, Or.inr ⟨hx, subset_closure hn⟩⟩
  have hFsub (n : ℕ) : F n ⊆ (D n)ᶜ := fun _ hx hD ↦ hDU n hD hx
  choose G hGo hFG hGD using fun n ↦
    normal_exists_closure_subset (hFc n) (hDc n).isOpen_compl (hFsub n)
  refine ⟨G, hGo, hFG, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hDu x
  exact hGD n (mem_iInter.mp hx n) hn

end OMA.R_mo_454499_R1_H2_R1
