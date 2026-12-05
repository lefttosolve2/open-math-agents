import OMAStatements.S_mo_342703
import Mathlib

/-!
Additive maps ℝ → ℝ are ℚ-linear maps, which correspond to functions on a Hamel basis of
cardinality 𝔠, so there are 𝔠 ^ 𝔠 of them. Also 𝔠 ^ 𝔠 = 2 ^ 𝔠 = #(Perm ℝ). Continuous
additive maps are x ↦ c * x, so there are 𝔠 of them.
-/

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_342703.main := by
  have h3 : (𝔠 : Cardinal.{0}) ^ 𝔠 = 2 ^ 𝔠 := Cardinal.power_self_eq Cardinal.aleph0_le_continuum
  refine ⟨?_, ?_, Cardinal.power_self_eq Cardinal.aleph0_le_continuum, ?_⟩
  · let e₁ : (ℝ →+ ℝ) ≃ (ℝ →ₗ[ℚ] ℝ) :=
      { toFun := fun f => f.toRatLinearMap
        invFun := fun g => g.toAddMonoidHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let b := Module.Basis.ofVectorSpace ℚ ℝ
    let e₂ : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) ≃ (ℝ →ₗ[ℚ] ℝ) :=
      (b.constr (M' := ℝ) ℚ).toEquiv
    have hι : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = 𝔠 := by
      rw [b.mk_eq_rank'', Real.rank_rat_real]
    rw [Cardinal.mk_congr e₁, ← Cardinal.mk_congr e₂, ← Cardinal.power_def, Cardinal.mk_real, hι]
  · rw [Cardinal.mk_perm_eq_two_power, Cardinal.mk_real]
    exact h3
  · let e : {f : ℝ →+ ℝ // Continuous f} ≃ ℝ :=
      { toFun := fun f => f.1 1
        invFun := fun c => ⟨AddMonoidHom.mulLeft c, continuous_const.mul continuous_id⟩
        left_inv := fun f => by
          apply Subtype.ext
          apply AddMonoidHom.ext
          intro x
          have h := map_real_smul f.1 f.2 x 1
          simp only [smul_eq_mul, mul_one] at h
          rw [AddMonoidHom.coe_mulLeft, h, mul_comm]
        right_inv := fun c => by
          simp only [AddMonoidHom.coe_mulLeft, mul_one] }
    exact (Cardinal.mk_congr e).trans Cardinal.mk_real
