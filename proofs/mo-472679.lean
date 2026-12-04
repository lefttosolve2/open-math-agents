import OMAStatements.S_mo_472679

-- Problem: mo-472679
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hinv
    obtain ⟨r, ⟨bH⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n)) H
    have hr : r ≤ n := by
      have h := Module.Basis.card_le_card_of_submodule H (Pi.basisFun ℤ (Fin n)) bH
      simpa using h
    have hAinj : Function.Injective (H.subtype.comp bH.equivFun.symm.toLinearMap) :=
      H.injective_subtype.comp bH.equivFun.symm.injective
    refine ⟨r, hr, H.subtype.comp bH.equivFun.symm.toLinearMap, hAinj, ?_, ?_⟩
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    · intro g
      have h0 : (ρ g).toLinearMap.comp (H.subtype.comp bH.equivFun.symm.toLinearMap) =
          (H.subtype.comp bH.equivFun.symm.toLinearMap).comp
            (bH.equivFun.toLinearMap.comp
              (((ρ g).toLinearMap.restrict (fun x hx => hinv g x hx)).comp
                bH.equivFun.symm.toLinearMap)) := by
        refine LinearMap.ext fun v => ?_
        show (ρ g) ((bH.equivFun.symm v : H) : Fin n → ℤ) =
          ((bH.equivFun.symm (bH.equivFun
            (((ρ g).toLinearMap.restrict (fun x hx => hinv g x hx))
              (bH.equivFun.symm v))) : H) : Fin n → ℤ)
        rw [LinearEquiv.symm_apply_apply]
        rfl
      refine ⟨_, h0, fun B hB => LinearMap.ext fun v => hAinj ?_⟩
      have h1 := LinearMap.congr_fun (hB.symm.trans h0) v
      exact h1
  · rintro ⟨r, hr, A, hA, hrange, hB⟩ g x hx
    subst hrange
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨B, hB1, _⟩ := hB g
    exact LinearMap.mem_range.mpr ⟨B v, (LinearMap.congr_fun hB1 v).symm⟩
