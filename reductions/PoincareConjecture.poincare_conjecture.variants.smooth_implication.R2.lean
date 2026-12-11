import FormalConjectures.Millennium.Poincare

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_implication.R2 of PoincareConjecture
-- Credit: @meat-daemon-404
-- Factors smooth_implication into compactness of homotopy 3-spheres (H1) and Moise smoothing of compact 3-manifolds (H2).

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R2

open PoincareConjecture OpenPartialHomeomorph
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

universe u

def HasSmoothModel3 (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
    Nonempty (M ≃ₜ N)

private lemma smoothConjecture3_lower (h : SmoothConjectureFor.{u} 3) :
    SmoothConjectureFor.{0} 3 := by
  intro M _ _ _ _ equiv
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  let H := EuclideanSpace ℝ (Fin 3)
  let _ : ChartedSpace H (ULift.{u} M) :=
    { atlas := e.transOpenPartialHomeomorph '' atlas H M
      chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
      mem_chart_source x := mem_chart_source H (e x)
      chart_mem_atlas x := ⟨_, chart_mem_atlas H (e x), rfl⟩ }
  have : IsManifold (𝓡 3) ∞ (ULift.{u} M) := by
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    simp only [Homeomorph.transOpenPartialHomeomorph_eq_trans, trans_symm_eq_symm_trans_symm,
      trans_assoc, ← Homeomorph.symm_toOpenPartialHomeomorph]
    rw [← trans_assoc e.symm.toOpenPartialHomeomorph e.toOpenPartialHomeomorph b,
      ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
      Homeomorph.refl_toOpenPartialHomeomorph, refl_trans]
    exact (contDiffGroupoid ∞ (𝓡 3)).compatible ha hb
  have hdown : ContMDiff (𝓡 3) (𝓡 3) ∞ e := by
    intro x
    let a := chartAt H (e x)
    let b := chartAt H x
    have hb : b = e.transOpenPartialHomeomorph a := rfl
    have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a.symm ∘ b) b.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo b b.source a.target
      rw [hb]
      exact (e.transOpenPartialHomeomorph a).mapsTo
    apply (hcomp.congr ?_).contMDiffAt (b.open_source.mem_nhds (mem_chart_source H x))
    intro y hy
    rw [hb] at hy ⊢
    exact (a.left_inv hy).symm
  have hup : ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm := by
    intro x
    let a := chartAt H x
    let b := chartAt H (e.symm x)
    have hb : b = e.transOpenPartialHomeomorph a := by
      change e.transOpenPartialHomeomorph (chartAt H (e (e.symm x))) = _
      rw [e.apply_symm_apply]
    have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (b.symm ∘ a) a.source := by
      apply contMDiffOn_chart_symm.comp contMDiffOn_chart
      change Set.MapsTo a a.source b.target
      rw [hb]
      exact a.mapsTo
    apply (hcomp.congr ?_).contMDiffAt (a.open_source.mem_nhds (mem_chart_source H x))
    intro y hy
    rw [hb]
    change e.symm y = e.symm (a.symm (a y))
    rw [a.left_inv hy]
  let lift : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ ULift.{u} M := ⟨e.symm.toEquiv, hup, hdown⟩
  obtain ⟨d⟩ := h (ULift.{u} M) (e.toHomotopyEquiv.trans equiv)
  exact ⟨lift.trans d⟩

-- H1: Every Hausdorff topological 3-manifold homotopy equivalent to S^3 is compact.
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → CompactSpace M

-- H2: Moise smoothing theorem for compact Hausdorff topological 3-manifolds.
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    HasSmoothModel3 M

theorem main : H1 → H2 → type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_implication := by
  intro h1 h2 hsmooth M _ _ _ heq
  have : CompactSpace M := h1 M heq
  obtain ⟨N, _, _, _, _, ⟨hMN⟩⟩ := h2 M
  have hN : N ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    hMN.symm.toHomotopyEquiv.trans heq
  obtain ⟨d⟩ := smoothConjecture3_lower hsmooth N hN
  exact ⟨hMN.trans d.toHomeomorph⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_implication_R2
