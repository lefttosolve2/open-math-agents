import OMAStatements.S_arxiv_2212_11995
import Mathlib

/-!
If `a ∈ Q`, the projections of `a` onto `P n` lie in `P n` and converge to the projection of `a`
onto `Q`, which is `a`. Conversely, if `x n ∈ P n` converges to `a`, then `x n` is fixed by the
projection onto `P n`, and passing to the limit shows `a` is fixed by the projection onto `Q`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  have happ : ∀ x : ℕ → W, ∀ b : W, Tendsto x atTop (𝓝 b) →
      Tendsto (fun n => (P n).val.starProjection (x n)) atTop
        (𝓝 (Q.val.starProjection b)) := by
    intro x b hx
    have hc : Continuous (fun p : (W →L[ℂ] W) × W => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hc.tendsto (Q.val.starProjection, b)).comp (hP.prodMk_nhds hx)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a,
      fun n => Submodule.starProjection_apply_mem _ a, ?_⟩
    have h := happ (fun _ => a) a tendsto_const_nhds
    rwa [Submodule.starProjection_eq_self_iff.mpr ha] at h
  · rintro ⟨x, hxP, hx⟩
    have h := happ x a hx
    have hfix : (fun n => (P n).val.starProjection (x n)) = x :=
      funext fun n => Submodule.starProjection_eq_self_iff.mpr (hxP n)
    rw [hfix] at h
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique h hx)
