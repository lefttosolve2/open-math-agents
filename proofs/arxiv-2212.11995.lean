import OMAStatements.S_arxiv_2212_11995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by

  intro W _ _ _ d _hd P Q hP a
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ _, ?_⟩
    have h1 : Filter.Tendsto (fun n => (P n).val.starProjection a) Filter.atTop
        (nhds (Q.val.starProjection a)) :=
      ((ContinuousLinearMap.apply ℂ W a).continuous.tendsto _).comp hP
    rwa [Submodule.starProjection_eq_self_iff.2 ha] at h1
  · rintro ⟨x, hx, hxa⟩
    have h1 : Filter.Tendsto (fun n => (P n).val.starProjection (x n)) Filter.atTop
        (nhds (Q.val.starProjection a)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := W)).continuous.tendsto
        (Q.val.starProjection, a)).comp (hP.prodMk_nhds hxa)
    have h2 : (fun n => (P n).val.starProjection (x n)) = x := by
      funext n
      exact Submodule.starProjection_eq_self_iff.2 (hx n)
    rw [h2] at h1
    exact Submodule.starProjection_eq_self_iff.1 (tendsto_nhds_unique h1 hxa)
