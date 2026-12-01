import OMAStatements.S_mo_116433

/-- The finite set of all variables generates the ambient polynomial ring, so its
adjoin contains every invariant. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116433.main) := by
  classical
  intro h
  let P := MvPolynomial (Fin 3) ℚ
  let k := FractionRing P
  let a : Fin 3 → Fin 16 → k := fun i _ => algebraMap P k (MvPolynomial.X i)
  have ha : AlgebraicIndependent ℚ a := by
    apply AlgebraicIndependent.of_comp (Pi.evalAlgHom ℚ (fun _ : Fin 16 => k) 0)
    exact (MvPolynomial.algebraicIndependent_X (Fin 3) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ P k) (IsFractionRing.injective P k)
  apply h ℚ k (algebraMap ℚ k).injective a ha
  refine ⟨Finset.univ.image MvPolynomial.X, fun p _ => ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, MvPolynomial.adjoin_range_X]
  exact Algebra.mem_top
