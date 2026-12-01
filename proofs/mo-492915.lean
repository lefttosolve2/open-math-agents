import OMAStatements.S_mo_492915
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_492915

private structure OmaPt : Type 1

private theorem omaAux.{w} (h : type_of% @OMA.S_mo_492915.main.{w}) : False := by
  haveI hsub : ∀ M : ModuleCat.{0} PUnit.{1}, Subsingleton M := fun M =>
    Module.subsingleton PUnit M
  have hK : ∀ K : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ, IsZero K := fun K => by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro i
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have hH : ∀ X : HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ), IsZero X :=
    fun X => (HomotopyCategory.quotient _ _).map_isZero (hK X.as)
  let K0 : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ :=
    (HasZeroObject.zero (C := CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ)).choose
  let Q0 : HomotopyCategory (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ)).obj K0
  letI cat : Category.{w} OmaPt :=
    { Hom := fun _ _ => PUnit.{w+1}
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  let L : CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ ⥤ OmaPt :=
    (Functor.const _).obj OmaPt.mk
  have heq : L.IsEquivalence :=
    { faithful := ⟨by
        intro X Y a b _
        exact (hK X).eq_of_src a b⟩
      full := ⟨by
        intro X Y g
        exact ⟨(hK X).to_ Y, rfl⟩⟩
      essSurj := ⟨fun d => ⟨K0, ⟨by
        cases d
        exact Iso.refl _⟩⟩⟩ }
  letI hder : HasDerivedCategory.{w} (ModuleCat.{0} PUnit.{1}) :=
    { D := OmaPt
      hD := cat
      L := L
      hL := Functor.IsLocalization.of_isEquivalence L _ (by
        intro X Y f _
        show IsIso f
        exact ⟨⟨(hK Y).to_ X, (hK X).eq_of_src _ _, (hK Y).eq_of_src _ _⟩⟩) }
  have hZD : ∀ X : DerivedCategory (ModuleCat.{0} PUnit.{1}), IsZero X := fun X => by
    haveI := Localization.essSurj (DerivedCategory.Qh (C := ModuleCat.{0} PUnit.{1}))
      (HomotopyCategory.quasiIso _ _)
    exact IsZero.of_iso (Functor.map_isZero _ (hH _))
      ((DerivedCategory.Qh (C := ModuleCat.{0} PUnit.{1})).objObjPreimageIso X).symm
  have hP : ∀ X : DerivedCategory (ModuleCat.{0} PUnit.{1}),
      HasFiniteDimensionalTotalCohomology ℚ PUnit.{1} X := fun X =>
    ⟨Set.finite_empty.subset fun n hn => hn (ModuleCat.isZero_of_subsingleton _),
      fun n => by
        letI := ModuleCat.moduleOfAlgebraModule (k := ℚ)
          ((DerivedCategory.homologyFunctor (ModuleCat.{0} PUnit.{1}) n).obj X)
        exact Module.Finite.of_finite⟩
  have hz : ∀ X Y : Dfd ℚ PUnit.{1}, Nonempty (Unique (X ⟶ Y)) := fun X Y =>
    ⟨{ default := (ObjectProperty.ι (HasFiniteDimensionalTotalCohomology ℚ PUnit.{1})).preimage
          ((hZD X.obj).to_ Y.obj)
       uniq := fun _ => (ObjectProperty.ι
          (HasFiniteDimensionalTotalCohomology ℚ PUnit.{1})).map_injective
          ((hZD X.obj).eq_of_src _ _) }⟩
  have hZ : ∀ X : Dfd ℚ PUnit.{1}, IsZero X := fun X => ⟨fun Y => hz X Y, fun Y => hz Y X⟩
  let O : Dfd ℚ PUnit.{1} := ⟨DerivedCategory.Qh.obj Q0, hP _⟩
  haveI : HasZeroObject (Dfd ℚ PUnit.{1}) := ⟨⟨O, hZ O⟩⟩
  haveI : HasFiniteCoproducts (Dfd ℚ PUnit.{1}) :=
    ⟨fun n => ⟨fun F => HasColimit.mk
      ⟨⟨O, { app := fun j => (hZ _).to_ O
             naturality := fun _ _ _ => (hZ _).eq_of_src _ _ }⟩,
        { desc := fun s => (hZ O).to_ s.pt
          fac := fun _ _ => (hZ _).eq_of_src _ _
          uniq := fun _ _ _ => (hZ _).eq_of_src _ _ }⟩⟩⟩
  let σ : ℤ → Submodule ℚ PUnit.{1} := fun _ => ⊥
  letI : GradedAlgebra σ :=
    { one_mem := (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)
      mul_mem := by
        intros
        exact (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)
      decompose' := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => DFinsupp.ext fun _ => Subsingleton.elim _ _ }
  have key : IsKrullSchmidtCategory (Dfd ℚ PUnit.{1}) := h ℚ PUnit.{1} σ
  obtain ⟨n, Y, -, -, hu⟩ := key O
  obtain ⟨e, -⟩ := hu (n + 1) (fun _ => O) (fun _ _ _ _ => Or.inl (hZ _))
    ⟨(hZ O).iso (hZ _)⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492915.main) := by
  intro h
  exact omaAux h
