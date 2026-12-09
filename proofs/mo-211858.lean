import OMAStatements.S_mo_211858

open OMA.S_mo_211858
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OMA.P_mo_211858

lemma id_acyclic (Y : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero (((𝟭 AddCommGrpCat.{0}).rightDerived (n + 1)).obj Y) := by
  let I := injectiveResolution Y
  let e := I.isoRightDerivedObj (𝟭 AddCommGrpCat.{0}) (n + 1) ≪≫
    (homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) (n + 1)).mapIso
      ((Functor.mapHomologicalComplexIdIso AddCommGrpCat.{0} (ComplexShape.up ℕ)).app I.cocomplex)
  exact IsZero.of_iso (I.cocomplex_exactAt_succ n).isZero_homology e

lemma not_injective_int : ¬ Injective (AddCommGrpCat.of ℤ) := by
  intro h
  let f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom { toFun := fun x => x + x
                          map_zero' := by simp
                          map_add' := by intro x y; abel }
  letI : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr (by
    intro a b hab
    let a' : ℤ := a
    let b' : ℤ := b
    have hab' : a' + a' = b' + b' := hab
    have hh : a' = b' := by omega
    exact hh)
  obtain ⟨g, hg⟩ := h.factors (𝟙 (AddCommGrpCat.of ℤ)) f
  have h1 := CategoryTheory.congr_fun hg (1 : ℤ)
  change g ((1 : ℤ) + 1) = (1 : ℤ) at h1
  rw [map_add] at h1
  let k : ℤ := g (1 : ℤ)
  have hk : k + k = 1 := h1
  omega

lemma split_from_equiv {C : Type*} [Category C] [Preadditive C]
    {A B : CochainComplex C ℕ} (e : HomotopyEquiv A B)
    (r : A.X 1 ⟶ A.X 0) (hr : A.d 0 1 ≫ r = 𝟙 _) :
    Nonempty (Retract (B.X 0) (B.X 1)) := by
  have hcomm : e.inv.f 0 = B.d 0 1 ≫ e.inv.f 1 ≫ r := by
    calc
      e.inv.f 0 = e.inv.f 0 ≫ A.d 0 1 ≫ r := by rw [hr, Category.comp_id]
      _ = B.d 0 1 ≫ e.inv.f 1 ≫ r := by
        rw [← Category.assoc, e.inv.comm, Category.assoc]
  have he := e.homotopyInvHomId.comm 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl), prevD_nat] at he
  have hz : B.d 0 0 = 0 := B.shape _ _ (by decide)
  simp only [Nat.zero_sub, hz, comp_zero, add_zero] at he
  rw [hcomm, Category.assoc] at he
  refine ⟨⟨B.d 0 1, (e.inv.f 1 ≫ r) ≫ e.hom.f 0 - e.homotopyInvHomId.hom 1 0, ?_⟩⟩
  rw [Preadditive.comp_sub, he]
  abel

end OMA.P_mo_211858

open OMA.P_mo_211858

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211858.main) := by
  intro h
  let X := AddCommGrpCat.of ℤ
  let F := 𝟭 AddCommGrpCat.{0}
  let R : AcyclicResolution F X :=
    { complex := (CochainComplex.single₀ AddCommGrpCat.{0}).obj X
      ι := 𝟙 _
      exactness := inferInstance
      acyclic := fun j k => id_acyclic _ k }
  obtain ⟨I, ⟨e⟩⟩ := h AddCommGrpCat.{0} AddCommGrpCat.{0} F X R
  let A := Augmented R.ι
  let B := Augmented I.ι
  let η := Functor.mapHomologicalComplexIdIso AddCommGrpCat.{0} (ComplexShape.up ℕ)
  let e' : HomotopyEquiv A B :=
    (HomotopyEquiv.ofIso (η.app A).symm).trans (e.trans (HomotopyEquiv.ofIso (η.app B)))
  have hr : A.d 0 1 ≫ (𝟙 X) = 𝟙 X := by
    change (𝟙 X) ≫ (𝟙 X) = 𝟙 X
    simp
  obtain ⟨q⟩ := split_from_equiv e' (𝟙 X) hr
  haveI : Injective (B.X 1) := I.injective 0
  exact not_injective_int q.injective
