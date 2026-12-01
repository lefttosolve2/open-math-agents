import OMAStatements.S_mo_242399

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_242399.main := by
  intro k K L Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y sX sY f _ _ x _ y _ hxf σ
  simp only [Category.assoc]
  rw [hxf, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext a
  simp [← IsScalarTower.algebraMap_apply K L Ω]
