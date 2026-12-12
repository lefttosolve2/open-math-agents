import OMAStatements.S_mo_446100

open OMA.S_mo_446100
open LieAlgebra
open LieModule

theorem OMA.solution : type_of% @OMA.S_mo_446100.main := by
  intro L _ _ _ _ H _ _
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  · intro b i
    exact b.root_mem_span_int i
  · intro x y
    let P := LieAlgebra.IsKilling.rootSystem H
    have hcast (z : RealCorootSpace H) (i : H.root) :
        ((((realRootSystem H).root' i) z : ℝ) : ℂ) = (P.root' i) z := by
      have : P.IsValuedIn ℝ := RootPairing.IsValuedIn.trans P (T := ℤ) (S := ℝ)
      change algebraMap ℝ ℂ ((realRootSystem H).toLinearMap ((realRootSystem H).root i) z) =
        (P.toLinearMap (P.root i)) z
      exact RootPairing.restrictScalars_toLinearMap_apply_apply (P := P) (K := ℝ)
        ((realRootSystem H).root i) z
    rw [← LieAlgebra.IsKilling.corootForm_rootSystem_eq_killing H]
    simp only [RootPairing.corootForm_apply_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcast x i, hcast y i]
  · intro x y
    rw [dualKillingForm]
    simp only [LinearMap.BilinForm.comp_apply]
    exact (RootPairing.rootForm_symmetric (realRootSystem H).flip).eq _ _
  · intro x hx
    rw [dualKillingForm]
    simp only [LinearMap.BilinForm.comp_apply]
    apply (show ∀ y : RealCorootSpace H, y ≠ 0 → 0 < (realRootSystem H).CorootForm y y from
      fun y hy => by
        change 0 < (realRootSystem H).flip.RootForm y y
        apply RootPairing.rootForm_pos_of_ne_zero
        · simp
        · exact hy)
    have hz : (realRootSystem H).flip.PolarizationEquiv.symm x ≠ 0 := by
      simpa using (realRootSystem H).flip.PolarizationEquiv.symm.injective.ne hx
    exact hz
