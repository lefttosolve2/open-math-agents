import OMAStatements.S_mo_406497
import Mathlib

namespace W234

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject

universe u v

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [IsTriangulated T]

noncomputable def F (P : ObjectProperty T) [P.IsTriangulated] : T ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of (∀ Y : T, P.trW.Q.obj Y ⟶ P.trW.Q.obj X)
  map {X X'} f := AddCommGrpCat.ofHom
    { toFun := fun g Y => g Y ≫ P.trW.Q.map f
      map_zero' := by funext Y; simp
      map_add' := by intro a b; funext Y; simp [Preadditive.add_comp] }
  map_id X := by ext g Y; simp
  map_comp f f' := by ext g Y; simp

lemma isZero_Q (P : ObjectProperty T) [P.IsTriangulated] (Z : T) (hZ : P Z) :
    IsZero (P.trW.Q.obj Z) := by
  have hs : P.trW (0 : Z ⟶ 0) :=
    ObjectProperty.trW.mk P (contractible_distinguished₂ Z) (P.le_shift 1 Z hZ)
  have hiso : IsIso (P.trW.Q.map (0 : Z ⟶ 0)) := Localization.inverts P.trW.Q P.trW _ hs
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (P.trW.Q.obj Z) = P.trW.Q.map (0 : Z ⟶ 0) ≫ inv (P.trW.Q.map (0 : Z ⟶ 0)) := by simp
  rw [h1]
  have h3 : P.trW.Q.map (0 : Z ⟶ 0) ≫ inv (P.trW.Q.map (0 : Z ⟶ 0)) = 0 ≫ inv (P.trW.Q.map (0 : Z ⟶ 0)) := by
    congr 1; exact Functor.map_zero _ _ _
  rw [h3, zero_comp]

lemma of_isZero_Q (P : ObjectProperty T) [P.IsTriangulated] [P.IsStableUnderRetracts] (Z : T)
    (hZ : IsZero (P.trW.Q.obj Z)) : P Z := by
  have heq : P.trW.Q.map (𝟙 Z) = P.trW.Q.map 0 := hZ.eq_of_src _ _
  obtain ⟨Z', s, hs, hs0⟩ := (MorphismProperty.map_eq_iff_postcomp P.trW.Q P.trW _ _).1 heq
  simp only [Category.id_comp, zero_comp] at hs0
  subst hs0
  obtain ⟨C, g, h, hT, hC⟩ := hs
  have hR := rot_of_distTriang _ hT
  obtain ⟨e, -, he⟩ := exists_iso_binaryBiproduct_of_distTriang _ hR (by
    change -((shiftFunctor T 1).map (0 : Z ⟶ Z')) = 0
    rw [Functor.map_zero, neg_zero])
  have r : Retract (Z⟦(1 : ℤ)⟧) C :=
    { i := biprod.inr ≫ e.inv
      r := h
      retract := by
        change (biprod.inr ≫ e.inv) ≫ (Triangle.mk 0 g h).rotate.mor₂ = _
        rw [he]; simp; rfl }
  have h1 : P (Z⟦(1 : ℤ)⟧) := P.prop_of_retract r hC
  have h2 := P.le_shift (-1) _ h1
  exact P.prop_of_retract (Retract.ofIso ((shiftFunctorCompIsoId T (1 : ℤ) (-1) (by norm_num)).app Z).symm) h2

instance (P : ObjectProperty T) [P.IsTriangulated] : (F P).PreservesZeroMorphisms where
  map_zero X X' := by ext g; simp [F]; rfl

instance (P : ObjectProperty T) [P.IsTriangulated] : (F P).IsHomological where
  exact Tr hT := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    have hT' := P.trW.Q.map_distinguished Tr hT
    have hx' : ∀ Y, x Y ≫ P.trW.Q.map Tr.mor₂ = 0 := fun Y => congrFun hx Y
    choose y hy using fun Y => Triangle.coyoneda_exact₂ _ hT' (x Y) (hx' Y)
    exact ⟨y, by funext Y; exact (hy Y).symm⟩

end W234

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_406497.main := by
  intro T _ _ _ _ _ _ _ P _ _
  refine ⟨W234.F P, inferInstance, ?_⟩
  ext X
  constructor
  · intro hX
    have h0 := hX 0
    have hz : Limits.IsZero (P.trW.Q.obj (X⟦(0 : ℤ)⟧)) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      classical
      have := h0.eq_of_src (𝟙 ((W234.F P).obj (X⟦(0 : ℤ)⟧))) 0
      have h2 := congrArg (fun φ : (W234.F P).obj (X⟦(0 : ℤ)⟧) ⟶ (W234.F P).obj (X⟦(0 : ℤ)⟧) =>
        (show (∀ Y : T, P.trW.Q.obj Y ⟶ P.trW.Q.obj (X⟦(0 : ℤ)⟧)) from
          (AddCommGrpCat.Hom.hom φ) (Pi.single (X⟦(0 : ℤ)⟧) (𝟙 (P.trW.Q.obj (X⟦(0 : ℤ)⟧)))))
          (X⟦(0 : ℤ)⟧)) this
      have h3 : (Pi.single (X⟦(0 : ℤ)⟧) (𝟙 (P.trW.Q.obj (X⟦(0 : ℤ)⟧))) :
          ∀ Y : T, P.trW.Q.obj Y ⟶ P.trW.Q.obj (X⟦(0 : ℤ)⟧)) (X⟦(0 : ℤ)⟧) = 0 := h2
      rwa [Pi.single_eq_same] at h3
    have := W234.of_isZero_Q P _ hz
    exact P.prop_of_retract (Retract.ofIso ((shiftFunctorZero T ℤ).app X).symm) this
  · intro hX n
    have : Subsingleton ((W234.F P).obj (X⟦n⟧)) :=
      ⟨fun a b => funext fun Y => (W234.isZero_Q P _ (P.le_shift n X hX)).eq_of_tgt _ _⟩
    exact AddCommGrpCat.isZero_of_subsingleton _
