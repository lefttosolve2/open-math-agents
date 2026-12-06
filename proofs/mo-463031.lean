import OMAStatements.S_mo_463031
import Mathlib
open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  have hfac : Q.map ψ.s ≫ φ = Q.map ψ.f := by
    rw [hψ, MorphismProperty.RightFraction.map_s_comp_map]
  haveI : IsIso (Q.map ψ.s) := Localization.inverts Q P.isoModSerre ψ.s ψ.hs
  refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hfac, ?_, ?_⟩
  · have := ObjectProperty.SerreClassLocalization.preservesKernel Q P ψ.f
    have hc := KernelFork.mapIsLimit _ (kernelIsKernel ψ.f) Q
    have h2 := KernelFork.isLimitOfIsLimitOfIff hc φ (asIso (Q.map ψ.s))
      (fun W χ => by rw [asIso_hom, hfac])
    exact ⟨_, ⟨h2⟩⟩
  · have := ObjectProperty.SerreClassLocalization.preservesCokernel Q P ψ.f
    have hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel ψ.f) Q
    have h0 : φ ≫ Q.map (cokernel.π ψ.f) = 0 := by
      rw [← cancel_epi (Q.map ψ.s), ← Category.assoc, hfac, ← Q.map_comp, cokernel.condition,
        Q.map_zero, comp_zero]
    refine ⟨h0, ⟨?_⟩⟩
    have h2 := CokernelCofork.isColimitOfIsColimitOfIff' hc φ
      (fun W χ => by
        simp only [← hfac, Category.assoc]
        constructor
        · intro h
          rw [← cancel_epi (Q.map ψ.s), comp_zero]
          exact h
        · intro h
          rw [h, comp_zero])
    exact h2
