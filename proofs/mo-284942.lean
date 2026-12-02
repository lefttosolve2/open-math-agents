import OMAStatements.S_mo_284942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  rw [isJacobsonRing_iff_prime_eq]
  intro Q hQ
  obtain ⟨P, hP, hQP⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  have := hP.isPrime
  have hS := h P
  have hdisj : Disjoint (P.primeCompl : Set A) Q := by
    rw [Set.disjoint_left]
    intro x hx hxQ
    exact hx (hQP hxQ)
  have hQ'prime : (Q.map (algebraMap A (Localization.AtPrime P))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ Q hQ hdisj
  have hcomap : (Q.map (algebraMap A (Localization.AtPrime P))).under A = Q :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl _ hQ hdisj
  have hj := (isJacobsonRing_iff_prime_eq.mp hS) _ hQ'prime
  have hm : Q.map (algebraMap A (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [← hj]
    apply le_antisymm
    · exact sInf_le ⟨IsLocalRing.le_maximalIdeal hQ'prime.ne_top,
        IsLocalRing.maximalIdeal.isMaximal _⟩
    · apply le_sInf
      rintro J ⟨_, hJ⟩
      exact (IsLocalRing.eq_maximalIdeal hJ).ge
  have hQP' : Q = P := by
    rw [← hcomap, hm]
    exact IsLocalization.AtPrime.under_maximalIdeal _ P
  subst hQP'
  exact Ideal.jacobson_eq_self_of_isMaximal
