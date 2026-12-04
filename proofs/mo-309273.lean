import OMAStatements.S_mo_309273

theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  let E := AlgebraicClosure F
  letI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ F E
  letI : IsAlgClosure ℚ E := ⟨AlgebraicClosure.isAlgClosed F, inferInstance⟩
  letI : Normal ℚ E := IsAlgClosure.normal ℚ E
  refine ⟨⟨IsAlgClosed.lift⟩, ?_, fun x => Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω x⟩
  intro f g
  letI : Algebra E Ω := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq fun q => (f.commutes q).symm
  let σ := g.restrictNormal' E
  have hs : f.comp σ.toAlgHom = g := by
    ext x
    exact g.restrictNormal_commutes E x
  refine ⟨σ,hs,?_⟩
  intro e he
  ext x
  exact f.injective (DFunLike.congr_fun (he.trans hs.symm) x)
