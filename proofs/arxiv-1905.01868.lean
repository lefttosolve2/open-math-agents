import OMAStatements.S_arxiv_1905_01868

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly hco hasm X Y W e τ
  let extendFullyFaithful := coassembly.fullyFaithfulROfIsIsoCounit
  let inclFullyFaithful := assembly.fullyFaithfulLOfIsIsoUnit
  let liftEquiv :
      (extend.obj (rest.obj X) ⟶ extend.obj (incl.obj (approx.obj (rest.obj Y)))) ≃
        (incl.obj W ⟶ rest.obj Y) :=
    extendFullyFaithful.homEquiv.symm.trans
      (e.symm.homFromEquiv.trans
        (inclFullyFaithful.homEquiv.symm.trans (assembly.homEquiv W (rest.obj Y)).symm))
  refine (existsUnique_congr fun lift => ?_).mpr
    (liftEquiv.bijective.existsUnique (e.hom ≫ rest.map τ))
  change _ ↔
    incl.map (inclFullyFaithful.preimage (e.hom ≫ extendFullyFaithful.preimage lift)) ≫
      assembly.counit.app (rest.obj Y) = e.hom ≫ rest.map τ
  rw [inclFullyFaithful.map_preimage, Category.assoc, cancel_epi]
  conv_lhs =>
    rw [← extendFullyFaithful.map_preimage lift, ← extend.map_comp]
  have hτ : coassembly.homEquiv X (rest.obj Y) (rest.map τ) =
      τ ≫ coassembly.unit.app Y := by
    simpa only [Category.comp_id, Adjunction.homEquiv_id] using
      (coassembly.homEquiv_naturality_left τ (𝟙 (rest.obj Y)))
  change (coassembly.homEquiv X (rest.obj Y)
    (extendFullyFaithful.preimage lift ≫ assembly.counit.app (rest.obj Y)) =
      τ ≫ coassembly.unit.app Y) ↔ _
  rw [← hτ]
  exact (coassembly.homEquiv X (rest.obj Y)).apply_eq_iff_eq
