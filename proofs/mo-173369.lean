import OMAStatements.S_mo_173369

theorem OMA.solution : type_of% @OMA.S_mo_173369.main := by
  intro R _ _
  let P := Polynomial R
  let Q := MvPolynomial Unit R
  let S := PowerSeries R
  let e : P ≃ₐ[R] Q := (MvPolynomial.uniqueAlgEquiv R Unit).symm
  letI : Algebra P Q := e.toRingEquiv.toRingHom.toAlgebra
  have : Module.Flat P Q := by
    let E : Q ≃ₗ[P] P :=
      { e.symm.toEquiv with
        map_add' := e.symm.map_add
        map_smul' := fun a b => by
          change e.symm (e a * b) = a * e.symm b
          rw [map_mul, e.symm_apply_apply] }
    exact Module.Flat.of_linearEquiv E
  have : IsScalarTower P Q S := by
    apply IsScalarTower.of_algebraMap_eq'
    apply Polynomial.ringHom_ext
    · intro r
      change algebraMap P S (Polynomial.C r) = algebraMap Q S (e (Polynomial.C r))
      rw [show e (Polynomial.C r) = MvPolynomial.C r by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) (Polynomial.C r) = _
        simp]
      simp [P, Q, S, PowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply', PowerSeries.C]
    · change algebraMap P S Polynomial.X = algebraMap Q S (e Polynomial.X)
      rw [show e Polynomial.X = MvPolynomial.X () by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ()) Polynomial.X = _
        simp]
      simp [P, Q, S, PowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply', PowerSeries.X]
  have : IsNoetherianRing Q := inferInstanceAs (IsNoetherianRing (MvPolynomial Unit R))
  let J := MvPolynomial.idealOfVars Unit R
  let F := MvPowerSeries.toAdicCompletionAlgEquiv Unit R
  have : Module.Flat Q S := by
    exact Module.Flat.of_linearEquiv F.toLinearEquiv
  exact Module.Flat.trans P Q S
