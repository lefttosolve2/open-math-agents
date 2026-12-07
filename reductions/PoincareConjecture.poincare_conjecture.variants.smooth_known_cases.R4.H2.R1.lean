import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4

/-!
Reduce the dimension-three branch to a compactness obstruction and the closed
smooth Poincaré theorem. The finite-chart and clopen-piece lemmas below are
from the parent reduction R1 by @suyuuki439425-del (Apache-2.0).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H2_R1

open Metric Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

/-- A homotopy retraction onto the three-sphere detects compactness of a
connected second-countable three-manifold. This is the dimension-three
specialization of the proved compactness obstruction in the parent R1.H1. -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  ∀ (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [PathConnectedSpace N] [SecondCountableTopology N],
    ∀ (g : C(S, N)) (r : C(N, S)),
      (r.comp g).Homotopic (ContinuousMap.id S) → CompactSpace N

/-- The smooth Poincaré theorem for closed simply-connected three-manifolds,
in the form of Morgan and Tian, Corollary 0.2. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [CompactSpace M] [SimplyConnectedSpace M],
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

lemma finite_chart_homotopy_core (H : Type*) [TopologicalSpace H] [SecondCountableTopology H]
    {M Y : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y] [CompactSpace Y]
    (e : M ≃ₕ Y) :
    ∃ U : TopologicalSpace.Opens M, SecondCountableTopology U ∧
      ∃ (g : C(Y, U)) (r : C(U, Y)), (r.comp g).Homotopic (ContinuousMap.id Y) := by
  classical
  let V (x : M) := (chartAt H x).source
  have hV (x : M) : IsOpen (V x) := (chartAt H x).open_source
  have hcover : range e.symm ⊆ ⋃ x, V x := fun y _ =>
    mem_iUnion.mpr ⟨y, mem_chart_source H y⟩
  obtain ⟨t, ht⟩ := (isCompact_range e.symm.continuous).elim_finite_subcover V hV hcover
  let U : TopologicalSpace.Opens M := ⟨⋃ x ∈ t, V x, isOpen_biUnion fun x _ => hV x⟩
  let W (i : t) : Set U := (Subtype.val : U → M) ⁻¹' V i.val
  have hW (i : t) : SecondCountableTopology (W i) := by
    have : SecondCountableTopology (V i.val) := (chartAt H i.val).secondCountableTopology_source
    have he : Topology.IsEmbedding (fun z : W i => z.val.val) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    exact (he.codRestrict (V i.val) (fun z => z.property)).secondCountableTopology
  have hU : SecondCountableTopology U := by
    apply secondCountableTopology_of_countable_cover (U := W)
      (fun i => (hV i.val).preimage continuous_subtype_val)
    apply eq_univ_of_forall
    intro z
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp z.property
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩
  let g : C(Y, U) := ⟨fun y => ⟨e.symm y, ht (mem_range_self y)⟩,
    e.symm.continuous.subtype_mk _⟩
  exact ⟨U, hU, g, e.toFun.restrict U, e.right_inv⟩

lemma compact_of_compact_open_piece {M : Type*} [TopologicalSpace M] [T2Space M]
    [PreconnectedSpace M] (U : TopologicalSpace.Opens M)
    (h : ∃ K : Set U, K.Nonempty ∧ IsOpen K ∧ IsCompact K) : CompactSpace M := by
  obtain ⟨K, hne, hopen, hcompact⟩ := h
  have hc := hcompact.image (continuous_subtype_val : Continuous (Subtype.val : U → M))
  have hclopen : IsClopen ((Subtype.val : U → M) '' K) :=
    ⟨hc.isClosed, U.isOpen.isOpenMap_subtype_val _ hopen⟩
  exact ⟨hclopen.eq_univ (hne.image _) ▸ hc⟩

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.H2 := by
  intro hcompact hclass M top haus charts smooth conn e
  let E := EuclideanSpace ℝ (Fin 3)
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  letI : SimplyConnectedSpace S :=
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4.sphere_simplyConnected_ge_two (n := 3) (by decide)
  obtain ⟨U, hU, g, r, hr⟩ := finite_chart_homotopy_core E e
  letI : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace E U
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  let V : Opens U := ⟨pathComponent (g s), IsOpen.pathComponent (g s)⟩
  have hg (z : S) : g z ∈ V := (PathConnectedSpace.joined s z).map g.continuous
  let gV : C(S, V) := ⟨fun z => ⟨g z, hg z⟩, g.continuous.subtype_mk _⟩
  let rV := r.restrict V
  letI : PathConnectedSpace V :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  letI : CompactSpace V := hcompact V gV rV hr
  letI : CompactSpace M := compact_of_compact_open_piece U
    ⟨V, ⟨g s, hg s⟩, V.isOpen, isCompact_iff_compactSpace.mpr inferInstance⟩
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  exact hclass M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R4_H2_R1
