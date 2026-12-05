import OMAStatements.S_arxiv_2309_16872
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2309.16872`: Normal cone of an exposed face under orthogonal projection

Because `W.starProjection` is self-adjoint and fixes every vector `w ∈ W`, we have
`inner ℝ (W.starProjection x) w = inner ℝ x w` for all `x : Space n` and `w ∈ W`.

Consequently, for any `w ∈ W` and `x ∈ K`, the point `W.starProjection x` lies in
`exposedFace (W.starProjection '' K) w` if and only if `x` lies in `exposedFace K w`.
Applying this equivalence both to `u ∈ W` and to an arbitrary direction `v ∈ W` shows that
`v ∈ normalCone P (exposedFace P u)` if and only if `v ∈ normalCone K (exposedFace K u)`.
-/

namespace OMA.S_arxiv_2309_16872.ProofAux

open OMA.S_arxiv_2309_16872 (Space exposedFace normalCone)

private lemma inner_starProjection_eq {n : ℕ} (W : Submodule ℝ (Space n))
    (x w : Space n) (hw : w ∈ W) :
    inner ℝ (W.starProjection x) w = inner ℝ x w := by
  rw [Submodule.inner_starProjection_left_eq_right W x w, Submodule.starProjection_eq_self_iff.2 hw]

private lemma mem_exposedFace_proj_iff {n : ℕ} (K : Set (Space n)) (W : Submodule ℝ (Space n))
    {w x : Space n} (hw : w ∈ W) (hx : x ∈ K) :
    W.starProjection x ∈ exposedFace (W.starProjection '' K) w ↔ x ∈ exposedFace K w := by
  simp only [exposedFace, Set.mem_sep_iff]
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h := hmax (W.starProjection y) ⟨y, hy, rfl⟩
    rwa [inner_starProjection_eq W y w hw, inner_starProjection_eq W x w hw] at h
  · rintro ⟨_, hmax⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [inner_starProjection_eq W y w hw, inner_starProjection_eq W x w hw]
    exact hmax y hy

private lemma main_proof : ∀ (n : ℕ) (K : Set (Space n)), K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ (W : Submodule ℝ (Space n)) (u : Space n), u ∈ W → u ≠ 0 →
    let P := W.starProjection '' K
    (W : Set (Space n)) ∩ normalCone P (exposedFace P u) =
      (W : Set (Space n)) ∩ normalCone K (exposedFace K u) := by
  intro n K _ _ _ W u hu _
  ext v
  simp only [Set.mem_inter_iff, SetLike.mem_coe, normalCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hvW, hsub⟩
    refine ⟨hvW, fun x hx => ?_⟩
    have hproj : W.starProjection x ∈ exposedFace (W.starProjection '' K) u :=
      (mem_exposedFace_proj_iff K W hu hx.1).2 hx
    exact (mem_exposedFace_proj_iff K W hvW hx.1).1 (hsub hproj)
  · rintro ⟨hvW, hsub⟩
    refine ⟨hvW, fun z hz => ?_⟩
    rcases hz.1 with ⟨x, hxK, rfl⟩
    have hx : x ∈ exposedFace K u := (mem_exposedFace_proj_iff K W hu hxK).1 hz
    exact (mem_exposedFace_proj_iff K W hvW hxK).2 (hsub hx)

end OMA.S_arxiv_2309_16872.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872.main :=
  OMA.S_arxiv_2309_16872.ProofAux.main_proof
