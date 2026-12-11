import OMAStatements.S_mo_506106
import Mathlib

/-!
The zero-dimensional case has a singleton cover. In positive dimension it
suffices to construct a good cover for locally closed manifold subsets of the
Hilbert cube. Local compactness makes the metrization embedding locally closed,
and a homeomorphism transports the cover along with all its finite intersections.
-/

namespace OMA.R_mo_506106_R1

open OMA.S_mo_506106 Set Filter Topology

private theorem weaklyLocallyCompact_of_charts {X : Type*} [TopologicalSpace X]
    {n : ℕ} (h : LocallyEuclidean n X) : WeaklyLocallyCompactSpace X := by
  constructor
  intro x
  obtain ⟨U, V, hU, hx, hV, ⟨e⟩⟩ := h x
  let _ : LocallyCompactSpace V := hV.locallyCompactSpace
  let _ : LocallyCompactSpace U := e.locallyCompactSpace_iff.mpr inferInstance
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
  refine ⟨Subtype.val '' K, hKc.image continuous_subtype_val, ?_⟩
  exact hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hKn

private theorem range_locallyClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] [T2Space Y] {f : X → Y} (hf : IsEmbedding f) :
    IsLocallyClosed (range f) := by
  let good := {W : Set Y | IsOpen W ∧ closure (range f) ∩ W ⊆ range f}
  refine ⟨⋃ W ∈ good, W, closure (range f), ?_, isClosed_closure, ?_⟩
  · exact isOpen_biUnion (fun W hW => hW.1)
  · apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds x
      obtain ⟨U, hUK, hU, hxU⟩ := mem_nhds_iff.mp hKn
      obtain ⟨W, hW, heq⟩ := hf.isInducing.isOpen_iff.mp hU
      have hsub : range f ∩ W ⊆ f '' K := by
        rintro _ ⟨⟨y, rfl⟩, hy⟩
        exact ⟨y, hUK (heq ▸ hy), rfl⟩
      have hclosed := (hKc.image hf.continuous).isClosed
      have hg : W ∈ good := by
        refine ⟨hW, hW.closure_inter.trans ((closure_mono hsub).trans ?_)⟩
        rw [hclosed.closure_eq]
        exact image_subset_range f K
      have hxW : f x ∈ W := by
        change x ∈ f ⁻¹' W
        rwa [heq]
      exact ⟨mem_iUnion.mpr ⟨W, mem_iUnion.mpr ⟨hg, hxW⟩⟩,
        subset_closure (mem_range_self x)⟩
    · rintro y ⟨hy, hyc⟩
      obtain ⟨W, h⟩ := mem_iUnion.mp hy
      obtain ⟨hW, hyW⟩ := mem_iUnion.mp h
      exact hW.2 ⟨hyc, hyW⟩

private theorem charts_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (e : X ≃ₜ Y) (h : LocallyEuclidean n X) : LocallyEuclidean n Y := by
  intro y
  obtain ⟨U, V, hU, hy, hV, ⟨c⟩⟩ := h (e.symm y)
  exact ⟨e '' U, V, e.isOpenMap U hU, ⟨e.symm y, hy, e.apply_symm_apply y⟩,
    hV, ⟨(e.image U).symm.trans c⟩⟩

private theorem cover_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (e : X ≃ₜ Y) (h : HasGoodCover n Y) : HasGoodCover n X := by
  classical
  obtain ⟨C, hOpen, hCover, hLocal, hInter⟩ := h
  let pull (U : C) := e ⁻¹' (U : Set Y)
  let D := range pull
  have hLocal' : LocallyFinite pull := hLocal.preimage_continuous e.continuous
  refine ⟨D, ?_, ?_, hLocal'.on_range, ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact (hOpen U U.property).preimage e.continuous
  · intro x
    obtain ⟨U, hU, hx⟩ := hCover (e x)
    exact ⟨pull ⟨U, hU⟩, mem_range_self _, hx⟩
  · intro F hF I hne
    let lift (U : D) : C := U.property.choose
    have hlift (U : D) : pull (lift U) = (U : Set X) := U.property.choose_spec
    let G : Finset C := F.image lift
    have hG : G.Nonempty := hF.image lift
    let B : Set Y := {y | ∀ U ∈ G, y ∈ (U : Set Y)}
    have heq : I = e ⁻¹' B := by
      ext x
      constructor
      · intro hx U hU
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
        have hv := hx V hV
        rwa [← hlift V] at hv
      · intro hx U hU
        rw [← hlift U]
        exact hx (lift U) (Finset.mem_image_of_mem lift hU)
    have hB : B.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨e x, show x ∈ e ⁻¹' B from heq ▸ hx⟩
    obtain ⟨c⟩ := hInter G hG hB
    rw [heq]
    exact ⟨((e.image (e ⁻¹' B)).trans (Homeomorph.setCongr (e.image_preimage B))).trans c⟩

private theorem cover_zero {X : Type*} [TopologicalSpace X]
    (h : LocallyEuclidean 0 X) : HasGoodCover 0 X := by
  classical
  have hopen (x : X) : IsOpen ({x} : Set X) := by
    obtain ⟨U, V, hU, hx, _, ⟨e⟩⟩ := h x
    have hsingle : U = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr (congrArg Subtype.val
        (e.injective (Subsingleton.elim (e ⟨y, hy⟩) (e ⟨x, hx⟩)))),
        fun hy => by simpa only [mem_singleton_iff.mp hy] using hx⟩
    exact hsingle ▸ hU
  let C := range (fun x : X => ({x} : Set X))
  have hf : LocallyFinite (fun x : X => ({x} : Set X)) := by
    intro x
    refine ⟨{x}, (hopen x).mem_nhds (mem_singleton x), (finite_singleton x).subset ?_⟩
    rintro y ⟨z, hz, hzx⟩
    exact mem_singleton_iff.mpr ((mem_singleton_iff.mp hz).symm.trans (mem_singleton_iff.mp hzx))
  refine ⟨C, ?_, fun x => ⟨{x}, mem_range_self x, mem_singleton x⟩, hf.on_range, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hopen x
  · intro F hF I hne
    obtain ⟨U, hU⟩ := hF
    obtain ⟨x, hx⟩ := U.property
    have hsub : I ⊆ {x} := by
      intro y hy
      change {x} = (U : Set X) at hx
      rw [hx]
      exact hy U hU
    obtain ⟨p, hp⟩ := hne
    have hI : Subsingleton I := ⟨fun a b => Subtype.ext
      ((mem_singleton_iff.mp (hsub a.property)).trans (mem_singleton_iff.mp (hsub b.property)).symm)⟩
    let _ : Unique I := ⟨⟨⟨p, hp⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨Homeomorph.homeomorphOfUnique I (Fin 0 → ℝ)⟩

private theorem compact_good_cover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} (C : Set (Set X)) (hOpen : ∀ U ∈ C, IsOpen U)
    (hCover : ∀ x : X, ∃ U ∈ C, x ∈ U)
    (hInter : ∀ F : Finset C, F.Nonempty →
      let I : Set X := {x | ∀ U ∈ F, x ∈ (U : Set X)}
      I.Nonempty → Nonempty (I ≃ₜ (Fin n → ℝ))) : HasGoodCover n X := by
  classical
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover ((↑) : C → Set X)
    (fun U => hOpen U U.property) (by
      intro x _
      obtain ⟨U, hU, hx⟩ := hCover x
      exact mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
  let D : Set (Set X) := Subtype.val '' (T : Set C)
  have hDC : D ⊆ C := by
    rintro _ ⟨U, _, rfl⟩
    exact U.property
  let _ : Finite D := (T.finite_toSet.image Subtype.val).to_subtype
  refine ⟨D, fun U hU => hOpen U (hDC hU), ?_, locallyFinite_of_finite _, ?_⟩
  · intro x
    obtain ⟨U, hx⟩ := mem_iUnion.mp (hT (mem_univ x))
    obtain ⟨hU, hxU⟩ := mem_iUnion.mp hx
    exact ⟨U, ⟨U, hU, rfl⟩, hxU⟩
  · intro F hF I hI
    let G := F.image (Set.inclusion hDC)
    have heq : {x | ∀ U ∈ G, x ∈ (U : Set X)} = I := by
      ext x
      constructor
      · intro hx U hU
        exact hx (Set.inclusion hDC U) (Finset.mem_image_of_mem _ hU)
      · intro hx U hU
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
        exact hx V hV
    have hG := hF.image (Set.inclusion hDC)
    exact heq ▸ hInter G hG (heq.symm ▸ hI)

/-- Construct open covers with Euclidean finite intersections for closed
manifold subsets of the Hilbert cube. Compactness supplies a finite subcover. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ S : Set (ℕ → unitInterval), IsClosed S →
    LocallyEuclidean n S → ∃ C : Set (Set S),
      (∀ U ∈ C, IsOpen U) ∧ (∀ x : S, ∃ U ∈ C, x ∈ U) ∧
      ∀ F : Finset C, F.Nonempty →
        let I : Set S := {x | ∀ U ∈ F, x ∈ (U : Set S)}
        I.Nonempty → Nonempty (I ≃ₜ (Fin n → ℝ))

/-- Construct good covers in positive dimension for nonclosed manifold subsets
of the Hilbert cube that are open in their closures. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ S : Set (ℕ → unitInterval), IsLocallyClosed S →
    ¬ IsClosed S → LocallyEuclidean n S → HasGoodCover n S

theorem main : H1 → H2 → type_of% @OMA.S_mo_506106.main := by
  intro hcompact hnoncompact n X _ _ _ hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact cover_zero hX
  let _ : WeaklyLocallyCompactSpace X := weaklyLocallyCompact_of_charts hX
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let e := hf.toHomeomorph
  have hcharts := charts_homeomorph e hX
  apply cover_homeomorph e
  by_cases hclosed : IsClosed (range f)
  · let _ : CompactSpace (range f) := isCompact_iff_compactSpace.mp hclosed.isCompact
    obtain ⟨C, hOpen, hCover, hInter⟩ := hcompact n hn (range f) hclosed hcharts
    exact compact_good_cover C hOpen hCover hInter
  · exact hnoncompact n hn (range f) (range_locallyClosed hf) hclosed hcharts

end OMA.R_mo_506106_R1
