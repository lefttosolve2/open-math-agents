import OMAStatements.S_mo_347908

open Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hp
  dsimp only
  let y : L := MvPolynomial.aeval α g
  let c := ConjRootClass.mk K y
  let S := univ.image fun σ : L ≃ₐ[K] L => MvPolynomial.aeval (fun i => α (perm σ i)) g
  have hy (σ : L ≃ₐ[K] L) : σ y = MvPolynomial.aeval (fun i => α (perm σ i)) g := by
    change σ.toAlgHom (MvPolynomial.aeval α g) = _
    rw [MvPolynomial.comp_aeval_apply]
    simp only [AlgEquiv.coe_algHom, hp]
  have hS : c.carrier.toFinset = S := by
    ext z
    simp only [c, S, Set.mem_toFinset, ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk,
      mem_image, mem_univ, true_and, ← hy, isConjRoot_iff_exists_algEquiv]
  have he := ConjRootClass.minpoly.map_eq_prod c
  change (minpoly K y).map (algebraMap K L) = _ at he
  rw [hS] at he
  refine ⟨he, fun P hP => ?_⟩
  exact (Polynomial.map_injective _ (algebraMap K L).injective) (hP.trans he.symm)
