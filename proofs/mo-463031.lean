import OMAStatements.S_mo_463031

open OMA.S_mo_463031

namespace OMA.P_mo_463031

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

theorem main' (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (X Y : C) (φ : Q.obj X ⟶ Q.obj Y) :
  ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y), P.isoModSerre s ∧ Q.map s ≫ φ = Q.map f ∧
    (∃ h : (Q.map (kernel.ι f) ≫ Q.map s) ≫ φ = 0,
      Nonempty (IsLimit (KernelFork.ofι (Q.map (kernel.ι f) ≫ Q.map s) h))) ∧
    (∃ h : φ ≫ Q.map (cokernel.π f) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Q.map (cokernel.π f)) h))) := by
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  have hsφ : Q.map ψ.s ≫ φ = Q.map ψ.f := by
    rw [hψ]
    exact MorphismProperty.RightFraction.map_s_comp_map ψ Q _
  have hiso : IsIso (Q.map ψ.s) := Localization.inverts Q P.isoModSerre ψ.s ψ.hs
  have hpk := ObjectProperty.SerreClassLocalization.preservesKernel Q P ψ.f
  have hpc := ObjectProperty.SerreClassLocalization.preservesCokernel Q P ψ.f
  have hk : IsLimit ((KernelFork.ofι (kernel.ι ψ.f) (kernel.condition ψ.f)).map Q) :=
    (KernelFork.isLimitMapConeEquiv _ Q).1 (isLimitOfPreserves Q (kernelIsKernel ψ.f))
  have hc : IsColimit ((CokernelCofork.ofπ (cokernel.π ψ.f) (cokernel.condition ψ.f)).map Q) :=
    (CokernelCofork.isColimitMapCoconeEquiv _ Q).1
      (isColimitOfPreserves Q (cokernelIsCokernel ψ.f))
  have hk' := KernelFork.isLimitOfIsLimitOfIff hk φ (asIso (Q.map ψ.s)) (by
    intro W χ
    change χ ≫ Q.map ψ.f = 0 ↔ χ ≫ Q.map ψ.s ≫ φ = 0
    rw [hsφ])
  have hc' := CokernelCofork.isColimitOfIsColimitOfIff' hc φ (by
    intro W χ
    constructor
    · intro h
      rw [← cancel_epi (Q.map ψ.s), comp_zero, ← Category.assoc, hsφ]
      exact h
    · intro h
      rw [← hsφ, Category.assoc, h, comp_zero])
  refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hsφ, ⟨?_, ⟨hk'⟩⟩, ⟨?_, ⟨hc'⟩⟩⟩
  · rw [Category.assoc, hsφ, ← Q.map_comp, kernel.condition, Q.map_zero]
  · rw [← cancel_epi (Q.map ψ.s), comp_zero, ← Category.assoc, hsφ, ← Q.map_comp,
      cokernel.condition, Q.map_zero]

end OMA.P_mo_463031

theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  exact OMA.P_mo_463031.main' C D P Q X Y φ
