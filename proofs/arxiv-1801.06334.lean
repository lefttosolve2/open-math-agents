import OMAStatements.S_arxiv_1801_06334

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_06334.main := by
  intro K V _ _ _ p h
  let L : LieRing V :=
    { toAddCommGroup := inferInstance
      bracket := fun x y => p x y - p y x
      add_lie := fun x y z => by
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_add := fun x y z => by
        simp only [map_add, LinearMap.add_apply]
        abel
      lie_self := fun x => sub_self (p x x)
      leibniz_lie := fun x y z => by
        simp only [map_sub, LinearMap.sub_apply]
        linear_combination (norm := abel) h x y z - h x z y + h y z x }
  let M : @LieAlgebra K V _ L :=
    { toModule := inferInstance
      lie_smul := fun a x y => by
        change p x (a • y) - p (a • y) x = a • (p x y - p y x)
        simp only [map_smul, LinearMap.smul_apply, smul_sub] }
  exact ⟨L, M, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
