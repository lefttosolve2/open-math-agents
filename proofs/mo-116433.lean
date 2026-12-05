import OMAStatements.S_mo_116433

-- Disproof: the statement does not require the finite set s to consist of invariants,
-- so the 32 variables themselves generate a subalgebra containing every polynomial.

open OMA.S_mo_116433 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116433.main) := by
  intro h
  let K := FractionRing (MvPolynomial (Fin 3) ℚ)
  let a : Fin 3 → Fin 16 → K := fun i _ => algebraMap (MvPolynomial (Fin 3) ℚ) K (MvPolynomial.X i)
  have hind : AlgebraicIndependent ℚ a := by
    apply AlgebraicIndependent.of_comp (Pi.evalAlgHom ℚ (fun _ : Fin 16 => K) 0)
    have h1 := (MvPolynomial.algebraicIndependent_X (Fin 3) ℚ).map'
      (f := (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 3) ℚ) K))
      (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) K)
    exact h1
  apply h ℚ K (algebraMap ℚ K).injective a hind
  refine ⟨Finset.univ.image MvPolynomial.X, fun p _ => ?_⟩
  have : ((Finset.univ.image MvPolynomial.X : Finset (MvPolynomial Indet K)) :
      Set (MvPolynomial Indet K)) = Set.range MvPolynomial.X := by
    ext q; simp
  rw [this, MvPolynomial.adjoin_range_X]
  trivial