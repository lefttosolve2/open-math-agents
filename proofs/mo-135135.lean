import OMAStatements.S_mo_135135

namespace OMA.X_mo_135135
open CategoryTheory OMA.S_mo_135135

/-- The comparison from the constant simplicial set to the restricted constant presheaf. -/
def α (A : Type) : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶
    inclusion.op ⋙ (Functor.const Shapeᵒᵖ).obj A where
  app _ := 𝟙 A

/-- The unique map from the point to any object, in the opposite of `Shape`. -/
def t (n : Shapeᵒᵖ) : inclusion.op.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ n :=
  Quiver.Hom.op (show n.unop ⟶ (⟨0⟩ : Shape) from fun _ => 0)

lemma hom_to_zero {n : Shapeᵒᵖ}
    (f g : inclusion.op.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ n) : f = g := by
  apply Quiver.Hom.unop_inj
  funext x
  exact Subsingleton.elim (α := Fin 1) _ _

lemma t_comp {n m : Shapeᵒᵖ} (f : n ⟶ m) : t n ≫ f = t m := hom_to_zero _ _

/-- The descent of a cocone-like transformation. -/
def γ (A : Type) (G : Shapeᵒᵖ ⥤ Type)
    (β : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ inclusion.op ⋙ G) :
    (Functor.const Shapeᵒᵖ).obj A ⟶ G where
  app n := β.app (Opposite.op (SimplexCategory.mk 0)) ≫ G.map (t n)
  naturality n m f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc]
    rw [← G.map_comp, t_comp]

lemma fac (A : Type) (G : Shapeᵒᵖ ⥤ Type)
    (β : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ inclusion.op ⋙ G) :
    α A ≫ Functor.whiskerLeft inclusion.op (γ A G β) = β := by
  apply NatTrans.ext
  funext k
  have h := β.naturality (Quiver.Hom.op (k.unop.const (SimplexCategory.mk 0) 0) :
    Opposite.op (SimplexCategory.mk 0) ⟶ k)
  have h' : β.app k = β.app (Opposite.op (SimplexCategory.mk 0)) ≫
      G.map (inclusion.op.map (Quiver.Hom.op (k.unop.const (SimplexCategory.mk 0) 0))) :=
    (Category.id_comp _).symm.trans h
  rw [h']
  show 𝟙 A ≫ β.app (Opposite.op (SimplexCategory.mk 0)) ≫ G.map (t (inclusion.op.obj k)) = _
  rw [Category.id_comp]
  exact congrArg (fun z => β.app (Opposite.op (SimplexCategory.mk 0)) ≫ G.map z)
    (hom_to_zero _ _)

lemma uniq (A : Type) (G : Shapeᵒᵖ ⥤ Type)
    (δ : (Functor.const Shapeᵒᵖ).obj A ⟶ G) :
    δ = γ A G (α A ≫ Functor.whiskerLeft inclusion.op δ) := by
  apply NatTrans.ext
  funext n
  have h := δ.naturality (t n)
  have h' : δ.app n = δ.app (inclusion.op.obj (Opposite.op (SimplexCategory.mk 0))) ≫
      G.map (t n) := (Category.id_comp _).symm.trans h
  rw [h']
  show _ = (𝟙 A ≫ δ.app (inclusion.op.obj (Opposite.op (SimplexCategory.mk 0)))) ≫ G.map (t n)
  rw [Category.id_comp]

instance isLKE (A : Type) : ((Functor.const Shapeᵒᵖ).obj A).IsLeftKanExtension (α A) where
  nonempty_isUniversal := ⟨Limits.IsInitial.ofUniqueHom
    (fun Y => StructuredArrow.homMk (f := Functor.LeftExtension.mk _ (α A))
      (show (Functor.LeftExtension.mk ((Functor.const Shapeᵒᵖ).obj A) (α A)).right ⟶ Y.right from
        γ A Y.right Y.hom) (fac A Y.right Y.hom))
    (fun Y m => by
      apply StructuredArrow.hom_ext
      have hm : α A ≫ Functor.whiskerLeft inclusion.op m.right = Y.hom := StructuredArrow.w m
      have hu := uniq A Y.right m.right
      rw [hm] at hu
      exact hu)⟩

instance (A : Type) : IsIso (α A) := by
  have : ∀ k, IsIso ((α A).app k) := fun k => by
    exact (inferInstance : IsIso (𝟙 (A : Type)))
  exact NatIso.isIso_of_isIso_app _

end OMA.X_mo_135135

open CategoryTheory OMA.S_mo_135135 OMA.X_mo_135135 in
theorem OMA.solution : type_of% @OMA.S_mo_135135.main := by
  intro A
  rw [Functor.lanAdjunction_unit]
  let F : SimplexCategoryᵒᵖ ⥤ Type := (Functor.const _).obj A
  let F' : Shapeᵒᵖ ⥤ Type := (Functor.const _).obj A
  let φ : (inclusion.op.lan (H := Type 0)).obj F ⟶ F' :=
    Functor.descOfIsLeftKanExtension _ (inclusion.op.lanUnit.app F) F' (α A)
  have comm : inclusion.op.lanUnit.app F ≫ Functor.whiskerLeft inclusion.op φ = α A :=
    Functor.descOfIsLeftKanExtension_fac _ _ _ _
  have hφ : IsIso φ :=
    (Functor.isLeftKanExtension_iff_isIso φ (inclusion.op.lanUnit.app F) (α A) comm).1 inferInstance
  have h2 : IsIso (Functor.whiskerLeft inclusion.op φ) := inferInstance
  have h3 : IsIso (inclusion.op.lanUnit.app F ≫ Functor.whiskerLeft inclusion.op φ) := by
    rw [comm]; infer_instance
  exact IsIso.of_isIso_comp_right _ (Functor.whiskerLeft inclusion.op φ)
