import OMAStatements.S_mo_195212

open OMA.S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun α => MvPolynomial.X α + MvPolynomial.C α)
  let finv : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun α => MvPolynomial.X α - MvPolynomial.C α)
  have hleft : Function.LeftInverse finv f := by
    intro p
    have hcomp : finv.comp f = AlgHom.id ResidueField (MvPolynomial ResidueField ResidueField) := by
      apply MvPolynomial.algHom_ext
      intro α
      simp [f, finv]
    exact AlgHom.congr_fun hcomp p
  refine ⟨f, hleft.injective, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hg_surj : Function.Surjective g := by
    intro α
    refine ⟨MvPolynomial.constantCoeff (h (MvPolynomial.X α)), ?_⟩
    have hX := hh (MvPolynomial.X α)
    have hC := congrArg MvPolynomial.constantCoeff hX
    rw [MvPolynomial.constantCoeff_map] at hC
    simpa [f] using hC
  have _ : Algebra.FiniteType (ZMod 2) ResidueField :=
    Algebra.FiniteType.of_surjective g hg_surj
  have _ : Module.Finite (ZMod 2) ResidueField := Algebra.IsIntegral.finite
  have _ : Finite ResidueField := Module.finite_of_finite (ZMod 2)
  exact not_finite ResidueField
