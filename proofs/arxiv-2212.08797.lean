import OMAStatements.S_arxiv_2212_08797
import Mathlib

namespace OMA.PPinv

open scoped InnerProductSpace

theorem key {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (y : E) :
    OMA.S_arxiv_2212_08797.pseudoinverse A (A y) = (LinearMap.ker A)ᗮ.starProjection y := by
  unfold OMA.S_arxiv_2212_08797.pseudoinverse
  have hr : A.range.starProjection (A y) = A y :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A y)
  rw [hr]
  have hinj : Function.Injective (fun z : (LinearMap.ker A)ᗮ => A z) := by
    intro z z' h
    simp only at h
    have h1 : ((z : E) - z') ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    have h2 : ((z : E) - z') ∈ (LinearMap.ker A)ᗮ := Submodule.sub_mem _ z.2 z'.2
    have h3 : ((z : E) - z') ∈ LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ := ⟨h1, h2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
    exact Subtype.ext h3
  have hmem : (LinearMap.ker A)ᗮ.starProjection y ∈ (LinearMap.ker A)ᗮ :=
    Submodule.starProjection_apply_mem _ y
  have hPy : A ((LinearMap.ker A)ᗮ.starProjection y) = A y := by
    have h4 : y - (LinearMap.ker A)ᗮ.starProjection y ∈ LinearMap.ker A := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker A)ᗮ) y
      rwa [Submodule.orthogonal_orthogonal] at this
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
    exact h4.symm
  have h5 : Function.invFun (fun z : (LinearMap.ker A)ᗮ => A z) (A y) = ⟨_, hmem⟩ := by
    rw [← hPy]
    exact Function.leftInverse_invFun hinj _
  rw [h5]

end OMA.PPinv

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  intro E F _ _ _ _ _ _ A b x s hs
  subst hs
  have e1 : A s - A x = A (s - x) := (map_sub A s x).symm
  rw [e1, OMA.PPinv.key, OMA.PPinv.key]
  set K := (LinearMap.ker A)ᗮ
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection (s - x) K
  rw [Submodule.starProjection_orthogonal_val (K := K)] at hp
  have e2 : x + K.starProjection (s - x) - s = -((s - x) - K.starProjection (s - x)) := by abel
  have e3 : K.starProjection (x - s) = -K.starProjection (s - x) := by
    rw [← map_neg, neg_sub]
  rw [e2, norm_neg, e3, norm_neg, norm_sub_rev x s, hp]
  ring
