import OMAStatements.S_mo_343318

open OMA.S_mo_343318
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace OMA.P_mo_343318

universe u

theorem relative_zero (X : Type u) [TopologicalSpace X] :
    IsZero (relativeHomology X Set.univ 1) := by
  let f : TopCat.of (Set.univ : Set X) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let g : TopCat.of X ⟶ TopCat.of (Set.univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  have hg : g ≫ f = 𝟙 (TopCat.of X) := by
    apply TopCat.ext
    intro x
    rfl
  have hm : integerChains.map g ≫ integerChains.map f =
      𝟙 (integerChains.obj (TopCat.of X)) := by
    rw [← Functor.map_comp, hg]
    exact integerChains.map_id _
  letI : Epi (integerChains.map f) := epi_of_epi_fac hm
  exact (HomologicalComplex.homologyFunctor _ _ 1).map_isZero
    (isZero_cokernel_of_epi (integerChains.map f))

theorem homology_nonzero (X : Type u) [TopologicalSpace X] (x : X) :
    ¬ IsZero (((singularHomologyFunctor AddCommGrpCat.{u} 0).obj
      integerCoefficients).obj (TopCat.of X)) := by
  intro h
  let R : AddCommGrpCat.{u} := integerCoefficients
  let F : ZerothHomotopy X → AddCommGrpCat.{u} := fun _ => R
  have hz : IsZero (∐ F) :=
    h.of_iso (TopCat.singularHomology₀Iso (TopCat.of X) R).symm
  let i := ZerothHomotopy.mk x
  have he : (𝟙 R : R ⟶ R) = 0 := by
    rw [← Sigma.ι_desc (fun _ : ZerothHomotopy X => 𝟙 R) i]
    have : Sigma.ι F i = 0 := hz.eq_of_tgt _ _
    rw [this, zero_comp]
  have hs : Subsingleton R := AddCommGrpCat.isZero_iff_subsingleton.mp
    ((IsZero.iff_id_eq_zero R).mpr he)
  have hn : (0 : ULift.{u} ℤ) = 1 := hs.elim 0 1
  exact zero_ne_one hn

theorem fiber_element (X : Type u) [TopologicalSpace X] (A : Set X) (x : A) :
    Nonempty (InclusionFiber A x) := by
  let r : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let p : MoorePath X :=
    ⟨(ContinuousMap.const _ (x : X), r), by intro t ht; rfl⟩
  exact ⟨⟨(x, p), rfl, rfl⟩⟩

theorem counterexample : ¬ (type_of% @OMA.S_mo_343318.main.{u}) := by
  intro h
  let X := PUnit.{u + 1}
  let x : (Set.univ : Set X) := ⟨PUnit.unit, Set.mem_univ _⟩
  obtain ⟨e⟩ := h X Set.univ x 0
  obtain ⟨y⟩ := fiber_element X Set.univ x
  exact homology_nonzero _ y ((relative_zero X).of_iso e.symm)

end OMA.P_mo_343318

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343318.main) :=
  OMA.P_mo_343318.counterexample
