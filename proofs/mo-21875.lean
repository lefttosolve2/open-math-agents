import OMAStatements.S_mo_21875
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21875.main := by
  intro H M N ι κ _ _ _ _ _ _ _ _ _ _ b c μ ν hb hc height i₀ j₀ hi hj z
  classical
  let B := b.tensorProduct c
  have hB : ∀ p : ι × κ, B p = b p.1 ⊗ₜ[ℂ] c p.2 := fun p => Module.Basis.tensorProduct_apply' b c p
  have hBl : ∀ (h : H) (p : ι × κ), ⁅h, B p⁆ = (μ p.1 h + ν p.2 h) • B p := by
    intro h p
    rw [hB, TensorProduct.LieModule.lie_tmul_right, hb, hc, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, add_smul]
  have hrep : ∀ (h : H) (y : M ⊗[ℂ] N) (p : ι × κ),
      B.repr ⁅h, y⁆ p = (μ p.1 h + ν p.2 h) * B.repr y p := by
    intro h y p
    have := congrArg (fun T : (M ⊗[ℂ] N) →ₗ[ℂ] ℂ => T y)
      (show (Finsupp.lapply p ∘ₗ B.repr.toLinearMap ∘ₗ LieModule.toEnd ℂ H (M ⊗[ℂ] N) h) =
        (μ p.1 h + ν p.2 h) • (Finsupp.lapply p ∘ₗ B.repr.toLinearMap) from B.ext fun q => by
          simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply,
            LinearEquiv.coe_coe, Finsupp.lapply_apply, hBl, map_smul, Module.Basis.repr_self,
            Finsupp.smul_apply, smul_eq_mul]
          by_cases hpq : q = p
          · subst hpq; rfl
          · simp [Finsupp.single_apply, hpq])
    simpa using this
  constructor
  · rintro ⟨hz0, hz⟩
    have hsupp : ∀ p : ι × κ, B.repr z p ≠ 0 → p = (i₀, j₀) := by
      intro p hp
      have hfun : μ p.1 + ν p.2 = μ i₀ + ν j₀ := by
        ext h
        have h1 := hrep h z p
        rw [hz h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        simp only [LinearMap.add_apply]
        exact (mul_right_cancel₀ hp h1).symm
      have hh := congrArg height hfun
      rw [map_add, map_add] at hh
      by_contra hne
      by_cases h1 : p.1 = i₀
      · have h2 : p.2 ≠ j₀ := fun h2 => hne (Prod.ext h1 h2)
        have a1 := hj p.2 h2
        rw [h1] at hh
        linarith
      · have a1 := hi p.1 h1
        have a2 : height (ν p.2) ≤ height (ν j₀) := by
          by_cases h2 : p.2 = j₀
          · rw [h2]
          · exact (hj p.2 h2).le
        linarith
    have hzr : B.repr z = Finsupp.single (i₀, j₀) (B.repr z (i₀, j₀)) := by
      ext p
      by_cases hp : p = (i₀, j₀)
      · subst hp; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hp)]
        by_contra hne
        exact hp (hsupp p hne)
    have hzeq : z = B.repr z (i₀, j₀) • B (i₀, j₀) := by
      conv_lhs => rw [← B.repr.symm_apply_apply z, hzr]
      rw [Module.Basis.repr_symm_single]
    have hc0 : B.repr z (i₀, j₀) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hzeq
      exact hz0 hzeq
    refine ⟨Units.mk0 _ hc0, ?_⟩
    rw [Units.val_mk0, ← hB (i₀, j₀)]
    exact hzeq
  · rintro ⟨u, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · rw [← hB (i₀, j₀)]
      exact smul_ne_zero u.ne_zero (B.ne_zero _)
    · rw [lie_smul, ← hB (i₀, j₀), hBl h (i₀, j₀), smul_comm]
      rfl
