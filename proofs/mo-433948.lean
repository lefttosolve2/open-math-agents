import OMAStatements.S_mo_433948

/-!
For each `n` there are only finitely many simple graphs on `Fin n`, so it suffices to show that
each invariant ring `ℂ[x_1, …, x_n]^{Aut G}` is a finitely generated `ℂ`-algebra (Noether's
theorem); then `B` is the maximum, over all graphs, of the total degrees of a finite generating
set.

Finite generation: let `Aut G` act on `R = MvPolynomial (Fin n) ℂ` by renaming variables, and let
`I` be the invariant subalgebra.  Every invariant lies in `I`, so `Algebra.IsInvariant I R (Aut G)`
holds, and since `Aut G` is finite, `R` is integral over `I`
(`Algebra.IsInvariant.isIntegral`).  `R` is of finite type over `ℂ`, hence over `I`, so `R` is a
finite `I`-module.  The Artin–Tate lemma (`fg_of_fg_of_fg`) then shows `I` is of finite type
over `ℂ`.
-/

/-- Finite generation of the invariant ring of a graph's automorphism group. -/
theorem OMA.fg433948 {n : ℕ} (G : SimpleGraph (Fin n)) :
    (OMA.S_mo_433948.invariantSubalgebra G).FG := by
  set I := OMA.S_mo_433948.invariantSubalgebra G with hI
  letI act : MulSemiringAction (G ≃g G) (MvPolynomial (Fin n) ℂ) :=
    { smul := fun σ p => MvPolynomial.rename σ p
      one_smul := fun p => MvPolynomial.rename_id_apply p
      mul_smul := fun σ τ p => by
        show MvPolynomial.rename (⇑(σ * τ)) p = MvPolynomial.rename σ (MvPolynomial.rename τ p)
        rw [MvPolynomial.rename_rename]
        rfl
      smul_zero := fun σ => map_zero (MvPolynomial.rename σ)
      smul_add := fun σ p q => map_add (MvPolynomial.rename σ) p q
      smul_one := fun σ => map_one (MvPolynomial.rename σ)
      smul_mul := fun σ p q => map_mul (MvPolynomial.rename σ) p q }
  haveI : Algebra.IsInvariant I (MvPolynomial (Fin n) ℂ) (G ≃g G) :=
    ⟨fun b hb => ⟨⟨b, show ∀ σ : G ≃g G, MvPolynomial.rename σ b = b from fun σ => hb σ⟩, rfl⟩⟩
  haveI : Finite (G ≃g G) :=
    Finite.of_injective (fun σ : G ≃g G => (RelIso.toEquiv σ)) RelIso.toEquiv_injective
  haveI : Algebra.IsIntegral I (MvPolynomial (Fin n) ℂ) :=
    Algebra.IsInvariant.isIntegral I (MvPolynomial (Fin n) ℂ) (G ≃g G)
  haveI : Algebra.FiniteType I (MvPolynomial (Fin n) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ I (MvPolynomial (Fin n) ℂ)
  haveI : Module.Finite I (MvPolynomial (Fin n) ℂ) := Algebra.IsIntegral.finite
  have hAC : (⊤ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)).FG := Algebra.FiniteType.out
  have hBC : (⊤ : Submodule I (MvPolynomial (Fin n) ℂ)).FG := Module.Finite.fg_top
  have h := fg_of_fg_of_fg ℂ I (MvPolynomial (Fin n) ℂ) hAC hBC Subtype.val_injective
  exact I.fg_top.1 h

theorem OMA.solution : type_of% @OMA.S_mo_433948.main := by
  intro n
  choose t ht using fun G : SimpleGraph (Fin n) => OMA.fg433948 G
  refine ⟨Finset.univ.sup (fun G : SimpleGraph (Fin n) => (t G).sup MvPolynomial.totalDegree),
    fun G => ⟨t G, fun p hp => ⟨?_, ?_⟩, ht G⟩⟩
  · rw [← ht G]
    exact Algebra.subset_adjoin hp
  · exact (Finset.le_sup (f := MvPolynomial.totalDegree) hp).trans
      (Finset.le_sup (f := fun G : SimpleGraph (Fin n) => (t G).sup MvPolynomial.totalDegree)
        (Finset.mem_univ G))
