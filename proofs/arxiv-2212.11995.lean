import OMAStatements.S_arxiv_2212_11995
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  have happ : ∀ {y : ℕ → W} {b : W}, Tendsto y atTop (𝓝 b) →
      Tendsto (fun n => (P n).val.starProjection (y n)) atTop
        (𝓝 (Q.val.starProjection b)) := by
    intro y b hy
    have hc : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (hc.tendsto _).comp (hP.prodMk_nhds hy)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a,
      fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have := happ (tendsto_const_nhds (x := a))
    rwa [Submodule.starProjection_eq_self_iff.mpr ha] at this
  · rintro ⟨x, hx, hxa⟩
    have h1 : ∀ n, (P n).val.starProjection (x n) = x n := fun n =>
      Submodule.starProjection_eq_self_iff.mpr (hx n)
    have h2 := happ hxa
    simp only [h1] at h2
    have := tendsto_nhds_unique h2 hxa
    exact Submodule.starProjection_eq_self_iff.mp this
