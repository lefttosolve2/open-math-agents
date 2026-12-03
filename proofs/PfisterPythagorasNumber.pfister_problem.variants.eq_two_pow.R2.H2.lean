import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-! The polynomial ring is integrally closed, so a rational square root would
give a polynomial square root of the irreducible polynomial X² + 1. -/

open Polynomial

theorem OMA.solution : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  rintro ⟨f, hf⟩
  let A := MvPolynomial (Fin 1) ℝ
  let F := MvRatFunc (Fin 1) ℝ
  let x : A := MvPolynomial.X 0
  have hs : algebraMap A F (1 + x ^ 2) = f 0 ^ 2 := by
    simpa [A, F, x, Fin.sum_univ_one, sq] using hf
  have hi : IsIntegral A (f 0 ^ 2) := hs ▸ isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hi
  have hpoly : 1 + x ^ 2 = q ^ 2 := IsFractionRing.injective A F (by rw [hs, map_pow, hq])
  let e := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
  have hx : e x = X := by simp [e, x, MvPolynomial.uniqueAlgEquiv_apply]
  have hirr : Irreducible (X ^ 2 - C (-1 : ℝ)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun t ↦ by nlinarith [sq_nonneg t])
  apply hirr.not_isSquare
  refine ⟨e q, ?_⟩
  simpa [map_add, map_pow, hx, add_comm, sq] using congrArg e hpoly
