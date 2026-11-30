import OMAStatements.S_mo_476317
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _ d h
  have : (tensorRight X).IsRightAdjoint := ⟨_, ⟨tensorRightAdjunction (ᘁX) X⟩⟩
  have : (tensorRight X).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  let e1 : (kernel d) ⊗ X ≅ kernel (d ▷ X) := PreservesKernel.iso (tensorRight X) d
  have h1 : e1.hom ≫ kernel.ι (d ▷ X) = kernel.ι d ▷ X :=
    (Iso.eq_inv_comp _).1 (PreservesKernel.iso_inv_ι (tensorRight X) d).symm
  let e2 : kernel (d ▷ X) ≅ kernel h :=
    (kernelIsIsoComp (λ_ X).inv (d ▷ X)).symm
  refine ⟨e1 ≪≫ e2, ?_⟩
  have h2 : e2.hom ≫ kernel.ι h = kernel.ι (d ▷ X) ≫ (λ_ X).hom := by
    simp [e2, h]
  simp only [Iso.trans_hom, Category.assoc, h2]
  rw [← Category.assoc, h1]
