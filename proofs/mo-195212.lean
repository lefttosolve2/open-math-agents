import OMAStatements.S_mo_195212

open MvPolynomial OMA.S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField := aeval fun a => X a + C a
  let inv : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField := aeval fun a => X a - C a
  have hleft : inv.comp f = AlgHom.id ResidueField _ := by
    ext a
    simp [f, inv]
  refine ⟨f, (show Function.LeftInverse inv f from fun p => AlgHom.congr_fun hleft p).injective,
    ?_⟩
  intro A _ _ _ g
  rintro ⟨h, hh⟩
  have hsurj : Function.Surjective g := by
    intro a
    refine ⟨constantCoeff (h (X a)), ?_⟩
    have he := congrArg constantCoeff (hh (X a))
    simpa [constantCoeff_map, f] using he
  let : Module.Finite (ZMod 2) A := Algebra.FormallyUnramified.finite_of_free (ZMod 2) A
  let e := (Module.finBasis (ZMod 2) A).repr
  let : Finite A := Finite.of_injective e e.injective
  let : Finite ResidueField := Finite.of_surjective g hsurj
  exact not_finite ResidueField
