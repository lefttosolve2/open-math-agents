import OMAStatements.S_mo_294263

open OMA.S_mo_294263 LieAlgebra LieModule LieAlgebra.IsKilling Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_294263.main := by
  classical
  intro L _ _ _ _ H _ h
  let A := Weight ℂ H L
  let V (α : A) : Submodule ℂ L := (rootSpace H α).toSubmodule
  have hds : DirectSum.IsInternal V := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ H L))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' ℂ H L))
  let v (α : A) := Module.finBasis ℂ (V α)
  let b := hds.collectedBasis v
  let μ (k : Σ α : A, Fin (Module.finrank ℂ (V α))) : ℂ := k.1 h
  have hdiag : LinearMap.toMatrix b b (ad ℂ L (h : L)) = Matrix.diagonal μ := by
    ext i j
    have hj : (ad ℂ L (h : L)) (b j) = μ j • b j :=
      lie_eq_smul_of_mem_rootSpace (hds.collectedBasis_mem v j) h
    rw [LinearMap.toMatrix_apply, hj, map_smul]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  let f (α : A) : ℂ[X] := (X - C (α h)) ^ Module.finrank ℂ (V α)
  have hpoly : (ad ℂ L (h : L)).charpoly = ∏ α : A, f α := by
    rw [← LinearMap.charpoly_toMatrix _ b, hdiag, Matrix.charpoly_diagonal, Fintype.prod_sigma]
    simp [μ, f]
  have hzrank : Module.finrank ℂ ((rootSpace H 0).toSubmodule) = Module.finrank ℂ H := by
    rw [rootSpace_zero_eq]
    rfl
  have hcz (α : A) : α ∈ H.rootᶜ ↔ α.IsZero := by
    simp [LieSubalgebra.root]
  have hroot : (∏ α ∈ H.root, f α) =
      ∏ α : H.root, (X - C ((IsKilling.rootSystem H).toLinearMap
        ((IsKilling.rootSystem H).root α) h)) := by
    calc
      _ = ∏ α : H.root, f α.1 := (Finset.prod_coe_sort H.root f).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun α _ => ?_
        change (X - C (α.1 h)) ^ Module.finrank ℂ (rootSpace H α.1) = X - C (α.1 h)
        rw [finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α), pow_one]
  have hzero : (∏ α ∈ H.rootᶜ, f α) = X ^ Module.finrank ℂ H := by
    by_cases hV : rootSpace H 0 = ⊥
    · have he : H.rootᶜ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro α ha
        have hα := (hcz α).1 ha
        apply α.genWeightSpace_ne_bot
        change rootSpace H (α : H → ℂ) = ⊥
        rwa [hα]
      have hm : (rootSpace H 0).toSubmodule = ⊥ := by rw [hV]; rfl
      rw [← hzrank, hm, finrank_bot, pow_zero, he, Finset.prod_empty]
    · let α₀ : A := ⟨0, hV⟩
      have he : H.rootᶜ = {α₀} := by
        ext α
        rw [hcz, Finset.mem_singleton]
        exact Weight.ext_iff' (χ₁ := α) (χ₂ := α₀)
      rw [he, Finset.prod_singleton]
      change (X - C (0 : ℂ)) ^ Module.finrank ℂ ((rootSpace H 0).toSubmodule) = _
      rw [hzrank, C_0, sub_zero]
  rw [hpoly, ← Finset.prod_compl_mul_prod H.root f, hzero, hroot]
  rfl
