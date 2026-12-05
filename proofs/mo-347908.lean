import OMAStatements.S_mo_347908

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm y S
  have hS : ∀ z, z ∈ S ↔ z ∈ (ConjRootClass.mk K y).carrier := by
    intro z
    rw [ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    have key : ∀ σ : L ≃ₐ[K] L, MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
      intro σ
      simp only [y]
      rw [show (fun i => α (perm σ i)) = fun i => σ (α i) from funext fun i => (hperm σ i).symm]
      rw [← AlgEquiv.coe_toAlgHom, MvPolynomial.comp_aeval_apply]
    simp only [key]
  let _ : Fintype (ConjRootClass.mk K y).carrier := Fintype.ofFinset S hS
  have hT : (ConjRootClass.mk K y).carrier.toFinset = S := by
    ext z; simp [hS]
  have h1 : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := by
    rw [← hT, ← ConjRootClass.minpoly.map_eq_prod, ConjRootClass.minpoly_mk]
  refine ⟨h1, fun P hP => ?_⟩
  exact Polynomial.map_injective _ (algebraMap K L).injective (hP.trans h1.symm)
