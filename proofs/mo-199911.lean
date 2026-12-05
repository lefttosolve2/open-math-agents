import OMAStatements.S_mo_199911
import Mathlib

/-!
# Proof for MathOverflow 199911

Source: https://mathoverflow.net/questions/199911

We prove both conjuncts of `OMA.S_mo_199911.main`:
1. The 1-dimensional subspace `U = ker(snd : ℂ × ℂ →ₗ[ℂ] ℂ)` is nontrivial, proper, and preserved
   by both `shear` and `shear⁻¹`, hence by every element of `Subgroup.zpowers shear`.
2. Any nonzero `shear`-invariant submodule `W ≤ ℂ × ℂ` contains `(1, 0)` (either scaling a vector
   `(v₁, 0)` directly, or taking `shear v - v = (v₂, 0)` when `v₂ ≠ 0`), so no two nonzero
   `shear`-invariant submodules can be disjoint.
-/

namespace OMA.P_mo_199911

open OMA.S_mo_199911

private lemma pow_mem_of_mem {U : Submodule ℂ (ℂ × ℂ)} (e : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (he : ∀ x ∈ U, e x ∈ U) : ∀ (n : ℕ) (x : ℂ × ℂ), x ∈ U → (e ^ n) x ∈ U := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      rw [pow_succ, LinearEquiv.mul_apply]
      exact ih (e x) (he x hx)

private lemma one_zero_mem_of_stable {U : Submodule ℂ (ℂ × ℂ)} (hU : U ≠ ⊥)
    (hstab : stableUnderShear U) : ((1 : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := fun h => hv0 (Prod.ext h hv2)
    have h_eq : ((1 : ℂ), (0 : ℂ)) = v.1⁻¹ • v := by
      ext <;> simp [hv2, inv_mul_cancel₀ hv1]
    rw [h_eq]
    exact U.smul_mem _ hvU
  · have hdiff : shear v - v ∈ U := U.sub_mem (hstab v hvU) hvU
    have hdiff_eq : shear v - v = (v.2, 0) := by
      ext <;> simp [shear]
    rw [hdiff_eq] at hdiff
    have h_eq : ((1 : ℂ), (0 : ℂ)) = v.2⁻¹ • (v.2, (0 : ℂ)) := by
      ext <;> simp [inv_mul_cancel₀ hv2]
    rw [h_eq]
    exact U.smul_mem _ hdiff

theorem mo_199911_proof : type_of% @OMA.S_mo_199911.main := by
  constructor
  · let U : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
    have hU_ne_bot : U ≠ ⊥ := by
      intro h
      have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U := by simp [U]
      rw [h, Submodule.mem_bot] at hmem
      simp at hmem
    have hU_ne_top : U ≠ ⊤ := by
      intro h
      have hmem : ((0 : ℂ), (1 : ℂ)) ∈ U := by
        rw [h]
        trivial
      simp [U] at hmem
    have h_shear : ∀ x ∈ U, shear x ∈ U := by
      intro x hx
      simpa [U, shear] using hx
    have h_shear_inv : ∀ x ∈ U, shear⁻¹ x ∈ U := by
      intro x hx
      change (shear.symm x).2 = 0
      simpa [U, shear] using hx
    refine ⟨U, hU_ne_bot, hU_ne_top, fun g x hx => ?_⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.prop
    rw [← hm]
    cases m with
    | ofNat n =>
        simpa using pow_mem_of_mem shear h_shear n x hx
    | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        exact pow_mem_of_mem shear⁻¹ h_shear_inv (n + 1) x hx
  · intro U V hU hV hUs hVs hdisj
    have hmem : ((1 : ℂ), (0 : ℂ)) ∈ U ⊓ V :=
      ⟨one_zero_mem_of_stable hU hUs, one_zero_mem_of_stable hV hVs⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    simp at hmem

end OMA.P_mo_199911

open OMA.P_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := mo_199911_proof
