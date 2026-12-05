import OMAStatements.S_arxiv_1905_01868

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx co assembly hc ha X Y W e τ
  let ff := co.fullyFaithfulROfIsIsoCounit
  let il := assembly.fullyFaithfulLOfIsIsoUnit
  let a := (assembly.homEquiv W (rest.obj Y)) (e.hom ≫ rest.map τ)
  let k := e.inv ≫ incl.map a
  have hk : k ≫ assembly.counit.app (rest.obj Y) = rest.map τ := by
    have he := (assembly.homEquiv W (rest.obj Y)).symm_apply_apply (e.hom ≫ rest.map τ)
    rw [assembly.homEquiv_counit] at he
    change incl.map a ≫ assembly.counit.app (rest.obj Y) = _ at he
    simp [k, Category.assoc, he]
  have key (k' : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y))) :
      co.unit.app X ≫ extend.map k' ≫ extend.map (assembly.counit.app (rest.obj Y)) =
      τ ≫ co.unit.app Y ↔ k' ≫ assembly.counit.app (rest.obj Y) = rest.map τ := by
    rw [← extend.map_comp]
    have hn : co.unit.app X ≫ extend.map (rest.map τ) = τ ≫ co.unit.app Y := by
      simpa using (co.unit.naturality τ).symm
    rw [← hn]
    exact (co.homEquiv X (rest.obj Y)).injective.eq_iff
  refine ⟨extend.map k, (key k).mpr hk, ?_⟩
  intro lift hlift
  let k' := ff.preimage lift
  have hm : extend.map k' = lift := ff.map_preimage lift
  rw [← hm] at hlift ⊢
  have h := (key k').mp hlift
  let a' := il.preimage (e.hom ≫ k')
  have hi : incl.map a' = e.hom ≫ k' := il.map_preimage _
  have ha' : (assembly.homEquiv W (rest.obj Y)).symm a' =
      (assembly.homEquiv W (rest.obj Y)).symm a := by
    rw [assembly.homEquiv_counit, hi, Category.assoc, h]
    exact ((assembly.homEquiv W (rest.obj Y)).symm_apply_apply _).symm
  have haa := (assembly.homEquiv W (rest.obj Y)).symm.injective ha'
  have he' : k' = k := by
    rw [haa] at hi
    have h' := congrArg (fun g => e.inv ≫ g) hi
    simpa [k, ← Category.assoc] using h'.symm
  rw [he']
