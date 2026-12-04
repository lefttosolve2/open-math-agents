import OMAStatements.S_mo_510048
import Mathlib

open scoped ComplexOrder InnerProductSpace

namespace OMA.Proof_mo_510048

theorem main_proof : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ h1
  constructor
  · rintro ⟨v, hv⟩
    let T0 : φ.PreGNS →ₗ[ℂ] H :=
      { toFun := fun b => π (φ.ofPreGNS b) v
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun c x => by simp [map_smul] }
    have hnorm : ∀ b, ‖T0 b‖ = ‖b‖ := by
      intro b
      have e1 : ((‖T0 b‖ : ℝ) : ℂ) ^ 2 = ((‖b‖ : ℝ) : ℂ) ^ 2 := by
        have h2 : ((‖b‖ : ℝ) : ℂ) ^ 2 = φ (star (φ.ofPreGNS b) * φ.ofPreGNS b) := by
          exact_mod_cast φ.preGNS_norm_sq b
        have e3 : ⟪T0 b, T0 b⟫_ℂ = ((‖T0 b‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
        rw [h2, ← e3, hv]
        show ⟪π (φ.ofPreGNS b) v, π (φ.ofPreGNS b) v⟫_ℂ = ⟪v, π (star (φ.ofPreGNS b) * φ.ofPreGNS b) v⟫_ℂ
        rw [map_mul, map_star, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      have e2 : ‖T0 b‖ ^ 2 = ‖b‖ ^ 2 := by exact_mod_cast e1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2
    refine ⟨⟨T0, hnorm⟩, fun a b => ?_⟩
    show π (φ.ofPreGNS (φ.leftMulMapPreGNS a b)) v = π a (π (φ.ofPreGNS b) v)
    simp [PositiveLinearMap.leftMulMapPreGNS]
  · rintro ⟨T, hT⟩
    refine ⟨T (φ.toPreGNS 1), fun a => ?_⟩
    have := hT a (φ.toPreGNS 1)
    rw [← this, LinearIsometry.inner_map_map, φ.preGNS_inner_def]
    simp [PositiveLinearMap.leftMulMapPreGNS]

end OMA.Proof_mo_510048

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := OMA.Proof_mo_510048.main_proof
