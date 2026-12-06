import OMAStatements.S_mo_347908

/-!
# Proof of MathOverflow 347908 (minimal polynomial from the Galois orbit)

Since `σ (α i) = α (perm σ i)`, evaluating `g` at `fun i => α (perm σ i)` equals `σ y`, where
`y = MvPolynomial.aeval α g`. Thus `S` is the Galois orbit `{σ y | σ : L ≃ₐ[K] L}`, which
coincides with the set of roots of `minpoly K y` in `L` (by `isConjRoot_iff_aeval_eq_zero` and
`isConjRoot_iff_exists_algEquiv`). Since `L / K` is Galois (hence normal and separable),
`(minpoly K y).map (algebraMap K L)` is monic, separable, and splits over `L`, so it equals
`∏ z ∈ S, (X - C z)`. Uniqueness of `P : Polynomial K` follows from injectivity of
`Polynomial.map (algebraMap K L)`.
-/

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm
  dsimp only
  set y : L := MvPolynomial.aeval α g
  set S : Finset L := Finset.univ.image fun σ : L ≃ₐ[K] L =>
    MvPolynomial.aeval (fun i => α (perm σ i)) g
  have haeval_sigma : ∀ σ : L ≃ₐ[K] L,
      MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    intro σ
    have hcomp : σ.toAlgHom.comp (MvPolynomial.aeval α) =
        MvPolynomial.aeval (fun i => α (perm σ i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [hperm σ i]
    exact (AlgHom.congr_fun hcomp g).symm
  have hS_orbit : ∀ z : L, z ∈ S ↔ ∃ σ : L ≃ₐ[K] L, σ y = z := by
    intro z
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, (haeval_sigma σ).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, haeval_sigma σ⟩
  have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hS_roots : S = ((minpoly K y).map (algebraMap K L)).roots.toFinset := by
    ext z
    rw [hS_orbit, Multiset.mem_toFinset, mem_roots ((minpoly.monic hy_int).map _).ne_zero,
      IsRoot.def, eval_map, ← aeval_def]
    rw [← isConjRoot_iff_aeval_eq_zero hy_int, isConjRoot_iff_exists_algEquiv]
    exact ⟨fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, AlgEquiv.symm_apply_apply]⟩,
      fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, AlgEquiv.symm_apply_apply]⟩⟩
  have hmap_eq : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := by
    rw [hS_roots, Finset.prod_eq_multiset_prod, Multiset.toFinset_val]
    have hnodup : ((minpoly K y).map (algebraMap K L)).roots.Nodup :=
      nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K y))
    rw [Multiset.dedup_eq_self.mpr hnodup]
    symm
    apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((minpoly.monic hy_int).map _)
    rw [← splits_iff_card_roots]
    exact Normal.splits (inferInstance : Normal K L) y
  refine ⟨hmap_eq, ?_⟩
  intro P hP
  apply Polynomial.map_injective (algebraMap K L) (FaithfulSMul.algebraMap_injective K L)
  rw [hP, hmap_eq]
