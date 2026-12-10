import OMAStatements.S_mo_127980

open OMA.S_mo_127980
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.P_mo_127980
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem split_tri {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
    [HasBinaryBiproducts T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (Y : T) (p : (Y ⊞ Y) ⟶ Y) (k : Y ⟶ (Y ⊞ Y)) (e : (Y ⊞ Y) ≅ (Y ⊞ Y))
    (h1 : e.hom ≫ biprod.snd = p) (h2 : k ≫ e.hom = biprod.inl) :
    Triangle.mk p (0 : Y ⟶ (shiftFunctor T (1 : ℤ)).obj Y) (-(shiftFunctor T (1 : ℤ)).map k)
      ∈ distinguishedTriangles (C := T) := by
  refine isomorphic_distinguished _
    (rot_of_distTriang _ (binaryBiproductTriangle_distinguished Y Y)) _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · erw [Category.comp_id, h1]
    rfl
  · erw [Category.comp_id, Category.id_comp]
    first | rfl | simp
  · erw [Category.id_comp, Preadditive.neg_comp, ← Functor.map_comp, h2]
    rfl

end OMA.P_mo_127980

theorem OMA.solution : type_of% @OMA.S_mo_127980.main := by
  intro T _ _ _ _ _ _ _ _ X Y f g C v w hC
  obtain ⟨D, a, b, hD⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle
    (CategoryTheory.Limits.biprod.lift f g)
  refine ⟨D, a, b, hD, fun i => ?_⟩
  have key : CategoryTheory.Pretriangulated.Triangle.mk
      (![CategoryTheory.Limits.biprod.fst, CategoryTheory.Limits.biprod.snd,
        CategoryTheory.Limits.biprod.desc (𝟙 Y) (𝟙 Y)] i)
      (0 : Y ⟶ (CategoryTheory.shiftFunctor T (1 : ℤ)).obj Y)
      (-(CategoryTheory.shiftFunctor T (1 : ℤ)).map
        (![CategoryTheory.Limits.biprod.inr, CategoryTheory.Limits.biprod.inl,
          CategoryTheory.Limits.biprod.lift (𝟙 Y) (-𝟙 Y)] i))
      ∈ CategoryTheory.Pretriangulated.distinguishedTriangles (C := T) := by
    fin_cases i
    · refine OMA.P_mo_127980.split_tri Y _ _
        ⟨CategoryTheory.Limits.biprod.lift CategoryTheory.Limits.biprod.snd
            CategoryTheory.Limits.biprod.fst,
          CategoryTheory.Limits.biprod.lift CategoryTheory.Limits.biprod.snd
            CategoryTheory.Limits.biprod.fst, ?_, ?_⟩ ?_ ?_ <;>
        (try apply CategoryTheory.Limits.biprod.hom_ext) <;>
        (try apply CategoryTheory.Limits.biprod.hom_ext') <;> simp
    · refine OMA.P_mo_127980.split_tri Y _ _ (CategoryTheory.Iso.refl _) ?_ ?_ <;> simp
    · refine OMA.P_mo_127980.split_tri Y _ _
        ⟨CategoryTheory.Limits.biprod.lift CategoryTheory.Limits.biprod.fst
            (CategoryTheory.Limits.biprod.desc (𝟙 Y) (𝟙 Y)),
          CategoryTheory.Limits.biprod.lift CategoryTheory.Limits.biprod.fst
            (CategoryTheory.Limits.biprod.snd - CategoryTheory.Limits.biprod.fst), ?_, ?_⟩ ?_ ?_ <;>
        (try apply CategoryTheory.Limits.biprod.hom_ext) <;>
        (try apply CategoryTheory.Limits.biprod.hom_ext') <;> simp
  have comm : CategoryTheory.Limits.biprod.lift f g ≫
      (![CategoryTheory.Limits.biprod.fst, CategoryTheory.Limits.biprod.snd,
        CategoryTheory.Limits.biprod.desc (𝟙 Y) (𝟙 Y)] i) = ![f, g, f + g] i := by
    fin_cases i <;> simp
  let O := CategoryTheory.Triangulated.someOctahedron comm hD key (hC i)
  exact ⟨O.m₁, O.m₃, O.mem, O.comm₁, O.comm₂, O.comm₃, O.comm₄⟩
