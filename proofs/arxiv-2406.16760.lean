import OMAStatements.S_arxiv_2406_16760
import Mathlib

/-!
Every nonzero `u ∈ U` is injective between spaces of equal dimension, hence invertible. Fix a
nonzero `u₁ ∈ U`. For `u₂ ∈ U` the endomorphism `u₁⁻¹ u₂` of `V` has an eigenvalue `c` (`ℂ` is
algebraically closed), so `u₂ - c u₁ ∈ U` is not injective, hence zero. Thus `U` is spanned by
`u₁` and `dim U ≤ 1`.
-/

open OMA.S_arxiv_2406_16760

namespace OMA.P_arxiv_2406_16760

theorem final :
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (U : Submodule ℂ (V →ₗ[ℂ] W)),
      Module.finrank ℂ V = Module.finrank ℂ W →
      (∀ u ∈ U, u ≠ 0 → Function.Injective u) →
      Module.finrank ℂ U + Module.finrank ℂ V ≤ Module.finrank ℂ W + 1 := by
  intro V W _ _ _ _ _ _ U hVW hU
  suffices h : Module.finrank ℂ U ≤ 1 by omega
  by_cases hbot : U = ⊥
  · subst hbot; simp
  obtain ⟨u₁, hu₁U, hu₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hinj : Function.Injective u₁ := hU u₁ hu₁U hu₁0
  have hsurj : Function.Surjective u₁ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hVW).1 hinj
  let e : V ≃ₗ[ℂ] W := LinearEquiv.ofBijective u₁ ⟨hinj, hsurj⟩
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply hu₁0
    ext v
    rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  refine finrank_le_one ⟨u₁, hu₁U⟩ (fun w => ?_)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ (w : V →ₗ[ℂ] W))
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hTx := hx.apply_eq_smul
  have hx0 := hx.2
  have hdiff : (w : V →ₗ[ℂ] W) - c • u₁ ∈ U := U.sub_mem w.2 (U.smul_mem c hu₁U)
  have hzero : (w : V →ₗ[ℂ] W) - c • u₁ = 0 := by
    by_contra hne
    have := hU _ hdiff hne
    apply hx0
    apply this
    rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
    have h1 : e (e.symm ((w : V →ₗ[ℂ] W) x)) = e (c • x) := by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hTx
      rw [hTx]
    rw [LinearEquiv.apply_symm_apply, map_smul] at h1
    rw [h1]
    rfl
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simp only [SetLike.val_smul]
  exact (sub_eq_zero.1 hzero).symm

end OMA.P_arxiv_2406_16760

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760.main :=
  OMA.P_arxiv_2406_16760.final
