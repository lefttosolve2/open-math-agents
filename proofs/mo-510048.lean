import OMAStatements.S_mo_510048

open ContinuousLinearMap
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ _
  constructor
  · rintro ⟨v, hv⟩
    let L : φ.PreGNS →ₗ[ℂ] H :=
      { toFun := fun x => π (φ.ofPreGNS x) v
        map_add' := fun x y => by simp [ContinuousLinearMap.add_apply]
        map_smul' := fun r x => by simp [ContinuousLinearMap.smul_apply] }
    have hi (x y : φ.PreGNS) : ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
      calc
        _ = ⟪v, (star (π (φ.ofPreGNS x)) * π (φ.ofPreGNS y)) v⟫_ℂ := by
          rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
          rfl
        _ = _ := by
          rw [← map_star, ← map_mul, ← hv, φ.preGNS_inner_def]
    let T : φ.PreGNS →ₗᵢ[ℂ] H :=
      { toLinearMap := L
        norm_map' := (LinearMap.norm_map_iff_inner_map_map L).mpr hi }
    refine ⟨T, fun a b => ?_⟩
    change π (a * φ.ofPreGNS b) v = π a (π (φ.ofPreGNS b) v)
    rw [map_mul, ContinuousLinearMap.mul_apply]
  · rintro ⟨T, hT⟩
    let e := φ.toPreGNS 1
    refine ⟨T e, fun a => ?_⟩
    rw [← hT a e, T.inner_map_map, φ.preGNS_inner_def]
    change φ a = φ (star 1 * (a * 1))
    simp
