import OMAStatements.S_mo_195212

/-!
# Non-descent of a polynomial automorphism from the algebraic closure of `𝔽₂`

-- Credit: @Oceanswave

Let `K = AlgebraicClosure (ZMod 2)`, and let `f : MvPolynomial K K →ₐ[K] MvPolynomial K K` be the
`K`-algebra automorphism mapping each variable `X α` to `X α + C α` (with inverse `X α ↦ X α - C α`).
If `f` descended to an `A`-algebra endomorphism `h` over an étale `ZMod 2`-algebra `A` with
`g : A →ₐ[ZMod 2] K`, then comparing constant terms of `map g (h (X α)) = X α + C α` would yield
`g (coeff 0 (h (X α))) = α` for every `α : K`, making `g` surjective. Yet every étale
`ZMod 2`-algebra is a finite-dimensional `ZMod 2`-module and hence finite, contradicting the
infinitude of the algebraically closed field `K`.
-/

open OMA.S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun α : ResidueField => MvPolynomial.X α + MvPolynomial.C α)
  let f_inv : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun α : ResidueField => MvPolynomial.X α - MvPolynomial.C α)
  have hcomp : f_inv.comp f = AlgHom.id ResidueField (MvPolynomial ResidueField ResidueField) := by
    apply MvPolynomial.algHom_ext
    intro α
    simp only [AlgHom.comp_apply, AlgHom.id_apply, f, f_inv, MvPolynomial.aeval_X, map_add,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_add_cancel]
  have hf_inj : Function.Injective f :=
    Function.LeftInverse.injective (fun p => by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun hcomp p)
  refine ⟨f, hf_inj, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hg_surj : Function.Surjective (⇑g) := by
    intro α
    have hX := hh (MvPolynomial.X α)
    rw [MvPolynomial.map_X] at hX
    have hfX : f (MvPolynomial.X α) = MvPolynomial.X α + MvPolynomial.C α := by
      simp only [f, MvPolynomial.aeval_X]
    rw [hfX] at hX
    have hcoeff := congrArg (MvPolynomial.coeff (0 : ResidueField →₀ ℕ)) hX
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_add, MvPolynomial.coeff_zero_X,
      MvPolynomial.coeff_zero_C, zero_add] at hcoeff
    exact ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X α)), hcoeff⟩
  have : Module.Finite (ZMod 2) A := Algebra.FormallyUnramified.finite_of_free (ZMod 2) A
  have : Finite A := Module.finite_of_finite (ZMod 2)
  have : Finite ResidueField := Finite.of_surjective (⇑g) hg_surj
  exact not_finite ResidueField
