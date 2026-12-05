import OMAStatements.S_arxiv_2212_11995
import Mathlib

open Filter Topology OMA.S_arxiv_2212_11995

/- Lemma 2.8 of Krylov, Mashanova-Golikova and Rybnikov, arXiv:2212.11995. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _ P Q hP a
  have apply_lim {x : ℕ → W} (hx : Tendsto x atTop (𝓝 a)) :
      Tendsto (fun n => (P n).val.starProjection (x n)) atTop (𝓝 (Q.val.starProjection a)) :=
    isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hP.prodMk_nhds hx)
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ _, ?_⟩
    simpa only [Submodule.starProjection_eq_self_iff.mpr ha] using apply_lim tendsto_const_nhds
  · rintro ⟨x, hx, hlim⟩
    have h := apply_lim hlim
    simp only [Submodule.starProjection_eq_self_iff.mpr (hx _)] at h
    exact Submodule.starProjection_eq_self_iff.mp (tendsto_nhds_unique h hlim)
