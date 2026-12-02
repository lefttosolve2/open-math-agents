import OMAStatements.S_mo_284942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨Q, hQ, hPQ⟩ := P.exists_le_maximal hP.ne_top
  have hQp : Q.IsPrime := hQ.isPrime
  have hJ := h Q
  have hdisj : Disjoint (Q.primeCompl : Set A) P := by
    rw [Set.disjoint_left]
    intro x hx hxP
    exact hx (hPQ hxP)
  have hprime : (Ideal.map (algebraMap A (Localization.AtPrime Q)) P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P hP hdisj
  have heq := (isJacobsonRing_iff_prime_eq.1 hJ) _ hprime
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ hprime.ne_top] at heq
  have h1 := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl
    (Localization.AtPrime Q) hP hdisj
  rw [← heq, Localization.AtPrime.under_maximalIdeal] at h1
  subst h1
  exact Ideal.jacobson_eq_self_of_isMaximal
