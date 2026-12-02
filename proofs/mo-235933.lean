import OMAStatements.S_mo_235933
import Mathlib

namespace OMA.MO235933

open Polynomial in
/-- A variable is not a square in a polynomial ring over a field. -/
theorem X_not_sq {K : Type} [Field K] {I : Type} (i : I) (p : MvPolynomial I K)
    (h : p ^ 2 = MvPolynomial.X i) : False := by
  have h1 := congrArg (MvPolynomial.aeval (R := K) (fun _ : I => (Polynomial.X : K[X]))) h
  rw [map_pow, MvPolynomial.aeval_X] at h1
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at h2
  omega

/-- A variable is not a square in a field of rational functions. -/
theorem X_not_sq_frac {K : Type} [Field K] {I : Type} (i : I)
    (y : FractionRing (MvPolynomial I K))
    (h : y ^ 2 = algebraMap (MvPolynomial I K) _ (MvPolynomial.X i)) : False := by
  have hint : IsIntegral (MvPolynomial I K) (y ^ 2) := by
    rw [h]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial I K) (by norm_num : 0 < 2) hint
  rw [← hp, ← map_pow] at h
  exact X_not_sq i p (IsFractionRing.injective (MvPolynomial I K) _ h)

end OMA.MO235933

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235933.main) := by
  rintro ⟨I, hI, ⟨φ⟩⟩
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (φ.symm (algebraMap (MvPolynomial I (AlgebraicClosure ℚ)) _ (MvPolynomial.X i)))
    (by norm_num : 0 < 2)
  refine OMA.MO235933.X_not_sq_frac i (φ z) ?_
  rw [← map_pow, hz, RingEquiv.apply_symm_apply]
