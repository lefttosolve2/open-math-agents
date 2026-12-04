import OMAStatements.S_mo_476317
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _
  intro d h
  have : (tensorRight X).IsRightAdjoint :=
    (tensorRightAdjunction (HasLeftDual.leftDual X) X).isRightAdjoint
  have : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
    (tensorRightAdjunction (HasLeftDual.leftDual X) X).rightAdjoint_preservesLimits
  refine ⟨PreservesKernel.iso (tensorRight X) d ≪≫
    (kernelIsIsoComp (λ_ X).inv (d ▷ X)).symm, ?_⟩
  simp only [h, kernelIsIsoComp, Iso.trans_hom, Iso.symm_hom, PreservesKernel.iso_hom,
    Category.assoc, kernel.lift_ι, IsIso.inv_hom_id_assoc]
  simp only [IsIso.Iso.inv_inv]
  rw [← Category.assoc]
  congr 1
  exact kernelComparison_comp_ι d (tensorRight X)
