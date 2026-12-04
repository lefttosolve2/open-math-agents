import OMAStatements.S_arxiv_2212_11995
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  have happ : ∀ (x : ℕ → W) (b : W), Tendsto x atTop (𝓝 b) →
      Tendsto (fun n => (P n).val.starProjection (x n)) atTop (𝓝 (Q.val.starProjection b)) := by
    intro x b hx
    have hc := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := W)).continuous
    exact (hc.tendsto _).comp (hP.prodMk_nhds hx)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have := happ (fun _ => a) a tendsto_const_nhds
    rwa [Submodule.starProjection_eq_self_iff.mpr ha] at this
  · rintro ⟨x, hxP, hx⟩
    have h1 := happ x a hx
    have h2 : (fun n => (P n).val.starProjection (x n)) = x := by
      funext n; exact Submodule.starProjection_eq_self_iff.mpr (hxP n)
    rw [h2] at h1
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique h1 hx)
