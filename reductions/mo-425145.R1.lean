import OMAStatements.S_mo_425145
import Mathlib

/-!
It suffices to construct an embedded representative of a map that factors
through a positive-degree map to the original submanifold, up to homotopy.
Functoriality gives the required multiple, reversing the fundamental class
handles negative multiples, and the empty manifold represents zero.
-/

namespace OMA.R_mo_425145_R1

open OMA.S_mo_425145 CategoryTheory Manifold
open scoped ContDiff Manifold

private theorem fundamental_neg {d : ℕ} {N : TopCat.{0}} {z : H d N}
    (hz : IsFundamentalClass d N z) : IsFundamentalClass d N (-z) := by
  intro x
  rw [map_neg]
  have h : -({(toRelH d N {x}ᶜ).hom z} : Set (relH d N {x}ᶜ)) =
      {-(toRelH d N {x}ᶜ).hom z} := by simp
  rw [← h, Submodule.span_neg]
  exact hz x

private theorem representable_neg {d c : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] {h : H d (TopCat.of M)}
    (hh : IsEmbeddedRepresentable d c M h) : IsEmbeddedRepresentable d c M (-h) := by
  obtain ⟨N, t, hT, hC, hChart, hSmooth, f, hf, z, hz, hh⟩ := hh
  refine ⟨N, t, hT, hC, hChart, hSmooth, f, hf, -z, fundamental_neg hz, ?_⟩
  rw [map_neg, hh]

private theorem representable_zero (d c : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] : IsEmbeddedRepresentable d c M 0 := by
  let _ : TopologicalSpace PEmpty := ⊥
  let _ := ChartedSpace.empty (EuclideanSpace ℝ (Fin d)) PEmpty
  let f : PEmpty → M := PEmpty.elim
  have hf : IsSmoothEmbedding (𝓡 d) (𝓡 (d + c)) ∞ f := by
    refine ⟨?_, Topology.IsEmbedding.of_subsingleton f⟩
    rw [IsImmersion]
    exact ⟨PUnit, inferInstance, inferInstance, fun x => PEmpty.elim x⟩
  exact ⟨PEmpty, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, hf, 0, fun x => PEmpty.elim x, map_zero _⟩

private theorem pushforward_comp (d : ℕ) {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) : pushforward d (f ≫ g) = pushforward d f ≫ pushforward d g := by
  have h : chainMap (f ≫ g) = chainMap f ≫ chainMap g := Functor.map_comp _ f g
  unfold pushforward
  rw [h]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- Given an embedded representative and a positive integer, construct another
closed oriented source with a map to the first of the prescribed homological
degree. Require that the composite into the ambient manifold be homotopic to
an embedding of the new source. -/
def H1 : Prop :=
  ∀ (d c : ℕ), 3 ≤ d → 3 ≤ c →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] [IsManifold (𝓡 (d + c)) ∞ M],
    ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N],
    ∀ (f : N → M) (hf : IsSmoothEmbedding (𝓡 d) (𝓡 (d + c)) ∞ f)
      (z : H d (TopCat.of N)), IsFundamentalClass d (TopCat.of N) z →
    ∀ k : ℤ, 0 < k →
      ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : CompactSpace P)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) P) (_ : IsManifold (𝓡 d) ∞ P)
        (q : C(P, N)) (g : P → M) (hg : IsSmoothEmbedding (𝓡 d) (𝓡 (d + c)) ∞ g)
        (w : H d (TopCat.of P)),
        IsFundamentalClass d (TopCat.of P) w ∧
        (pushforward d (TopCat.ofHom q)).hom w = k • z ∧
        ContinuousMap.Homotopic (⟨g, hg.isEmbedding.continuous⟩ : C(P, M))
          ((⟨f, hf.isEmbedding.continuous⟩ : C(N, M)).comp q)

/-- Homotopic maps from a compact domain induce the same map in integral
singular homology. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    (f g : C(X, Y)), ContinuousMap.Homotopic f g →
    pushforward d (TopCat.ofHom f) = pushforward d (TopCat.ofHom g)

theorem main : H1 → H2 → type_of% @OMA.S_mo_425145.main := by
  intro hconstruct hhom d c hd hc M _ _ _ _ _ _ h hh
  have positive (k : ℤ) (hk : 0 < k) : IsEmbeddedRepresentable d c M (k • h) := by
    obtain ⟨N, _, _, _, _, _, f, hf, z, hz, he⟩ := hh
    obtain ⟨P, t, hT, hC, hChart, hSmooth, q, g, hg, w, hw, hdeg, hhomotopy⟩ :=
      hconstruct d c hd hc M N f hf z hz k hk
    let F : C(N, M) := ⟨f, hf.isEmbedding.continuous⟩
    let G : C(P, M) := ⟨g, hg.isEmbedding.continuous⟩
    refine ⟨P, t, hT, hC, hChart, hSmooth, g, hg, w, hw, ?_⟩
    change (pushforward d (TopCat.ofHom G)).hom w = k • h
    rw [hhom d P M G (F.comp q) hhomotopy]
    change (pushforward d (TopCat.ofHom q ≫ TopCat.ofHom F)).hom w = k • h
    rw [pushforward_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hdeg, map_zsmul]
    exact congrArg (k • ·) he
  intro k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simpa only [neg_zsmul, neg_neg] using representable_neg (positive (-k) (neg_pos.mpr hk))
  · simpa only [zero_smul] using representable_zero d c M
  · exact positive k hk

end OMA.R_mo_425145_R1
