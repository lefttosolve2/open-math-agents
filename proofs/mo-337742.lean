import OMAStatements.S_mo_337742

open scoped TensorProduct
open OMA.S_mo_337742

theorem OMA.solution : type_of% @OMA.S_mo_337742.main := by
  intro F K L V _ _ _ _ _ _ _ _ _ _ h U
  obtain ⟨ell, hone⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  let down : K ⊗[F] V →ₗ[F] V :=
    (TensorProduct.lid F V).toLinearMap.comp (TensorProduct.map ell LinearMap.id)
  have ht (a : K) (v : V) : down (a ⊗ₜ[F] v) = ell a • v := by
    simp [down]
  have hmem (y : K ⊗[F] V) (hy : y ∈ U.baseChange K) : down y ∈ U := by
    change y ∈ (U : Submodule F V).baseChange K at hy
    obtain ⟨u, rfl⟩ := hy
    induction u with
    | zero => simp
    | tmul a v =>
      change down ((U : Submodule F V).subtype.baseChange K (a ⊗ₜ[F] v)) ∈ U
      rw [LinearMap.baseChange_tmul, ht]
      exact U.smul_mem _ v.property
    | add v w hv hw =>
      rw [map_add, map_add]
      exact U.add_mem hv hw
  have hcomm (x : L) (y : K ⊗[F] V) : down ⁅(1 : K) ⊗ₜ[F] x, y⁆ = ⁅x, down y⁆ := by
    induction y with
    | zero => simp
    | tmul a v =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ht, ht, lie_smul]
    | add v w hv hw => simp [lie_add, hv, hw]
  obtain ⟨P, hPmem, hPid, hPcomm⟩ := h (U.baseChange K)
  let inc : V →ₗ[F] K ⊗[F] V := TensorProduct.mk F K V 1
  let proj : V →ₗ[F] V := down.comp ((P.restrictScalars F).comp inc)
  change ∃ Q : V →ₗ[F] V, _
  have hformula (v : V) : proj v = down (P ((1 : K) ⊗ₜ[F] v)) := rfl
  refine ⟨proj, ?_, ?_, ?_⟩
  · intro v
    rw [hformula]
    exact hmem _ (hPmem _)
  · intro v hv
    rw [hformula, hPid _ (LieSubmodule.tmul_mem_baseChange_of_mem (N := U) (A := K) 1 hv), ht, hone, one_smul]
  · intro x v
    rw [hformula, hformula, ← hcomm, ← hPcomm]
    simp
