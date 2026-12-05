import OMAStatements.S_mo_195212

namespace OMA.P_mo_195212

open OMA.S_mo_195212 MvPolynomial

/-- Translation `X α ↦ C α + X α` on `MvPolynomial ResidueField ResidueField` is an
automorphism (hence injective), yet its constant coefficients sweep all of the infinite
field `ResidueField = AlgebraicClosure (ZMod 2)`, whereas any étale `ZMod 2`-algebra `A`
maps into a finite subalgebra of `ResidueField`. -/
theorem solution :
    ∃ f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
        MvPolynomial ResidueField ResidueField,
      Function.Injective f ∧
      ∀ (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.Etale (ZMod 2) A]
        (g : A →ₐ[ZMod 2] ResidueField),
        ¬ ∃ h : MvPolynomial ResidueField A →ₐ[A] MvPolynomial ResidueField A,
          ∀ p, MvPolynomial.map g.toRingHom (h p) = f (MvPolynomial.map g.toRingHom p) := by
  let f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    aeval (fun α : ResidueField => C α + X α)
  let finv : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    aeval (fun α : ResidueField => X α - C α)
  have hf_inj : Function.Injective f := by
    refine Function.LeftInverse.injective (g := finv) ?_
    intro p
    have hcomp : finv.comp f = AlgHom.id ResidueField _ := by
      apply MvPolynomial.algHom_ext
      intro α
      simp [f, finv]
    exact congrArg (fun φ => φ p) hcomp
  refine ⟨f, hf_inj, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  -- Every `α : ResidueField` lies in the range of `g` via the constant coefficient of `h (X α)`.
  have hg_surj : Function.Surjective g := by
    intro α
    refine ⟨MvPolynomial.coeff 0 (h (X α)), ?_⟩
    have hα := hh (X α)
    have hcoef := congrArg (MvPolynomial.coeff 0) hα
    rw [MvPolynomial.coeff_map, MvPolynomial.map_X] at hcoef
    simp only [f, aeval_X, coeff_add, coeff_zero_C, coeff_zero_X, add_zero] at hcoef
    exact hcoef
  -- Yet `A` is of finite type over `ZMod 2` and `ResidueField` is algebraic over `ZMod 2`,
  -- so `ResidueField` would be finite over `ZMod 2`, hence finite — contradicting `IsAlgClosed`.
  have hft : Algebra.FiniteType (ZMod 2) ResidueField :=
    Algebra.FiniteType.of_surjective g hg_surj
  have hint : Algebra.IsIntegral (ZMod 2) ResidueField :=
    Algebra.IsAlgebraic.isIntegral
  have hfin_mod : Module.Finite (ZMod 2) ResidueField :=
    Algebra.IsIntegral.finite (R := ZMod 2) (A := ResidueField)
  have hfin : Finite ResidueField := Module.finite_of_finite (ZMod 2)
  haveI : Fintype ResidueField := Fintype.ofFinite ResidueField
  let P : Polynomial ResidueField := (∏ a : ResidueField, (Polynomial.X - Polynomial.C a)) + 1
  have hP_deg : P.degree ≠ 0 := by
    have hprod_monic : (∏ a : ResidueField, (Polynomial.X - Polynomial.C a)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
    have hprod_ndeg : (∏ a : ResidueField, (Polynomial.X - Polynomial.C a)).natDegree =
        Fintype.card ResidueField := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
      simp [Polynomial.natDegree_X_sub_C]
    have h1_lt : (1 : Polynomial ResidueField).degree <
        (∏ a : ResidueField, (Polynomial.X - Polynomial.C a)).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_ndeg]
      exact WithBot.coe_lt_coe.mpr Fintype.card_pos
    have hP_eq : P.degree = (∏ a : ResidueField, (Polynomial.X - Polynomial.C a)).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt h1_lt
    rw [hP_eq, Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_ndeg]
    exact ne_of_gt (WithBot.coe_pos.mpr Fintype.card_pos)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_deg
  have heval : P.eval r = 1 := by
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod]
    have hzero : ∏ a : ResidueField, (Polynomial.X - Polynomial.C a).eval r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    rw [hzero, zero_add]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact one_ne_zero hr

end OMA.P_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main :=
  OMA.P_mo_195212.solution
