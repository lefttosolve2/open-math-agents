import OMAStatements.S_mo_284942
import Mathlib

/-!
Proof of mo-284942 (the answer is yes). Let `P` be a prime of `A` and `m ⊇ P` a maximal ideal.
In the local Jacobson ring `A_m` the prime `P A_m` equals its Jacobson radical, which in a local
ring is the maximal ideal; pulling back gives `P = m`. So every prime of `A` is maximal, and
then `A` is Jacobson.
Credit: @yhay81
-/

open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ h
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P hP.ne_top
  haveI := h m
  have hd : Disjoint (m.primeCompl : Set A) P := by
    rw [Set.disjoint_left]
    intro x hx hxP
    exact hx (hPm hxP)
  set Q := P.map (algebraMap A (Localization.AtPrime m))
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ P hP hd
  have hQj : Q.jacobson = Q := (isJacobsonRing_iff_prime_eq.1 (h m)) Q hQ
  rw [IsLocalRing.jacobson_eq_maximalIdeal Q hQ.ne_top] at hQj
  have hPeq : P = m := by
    have h1 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl
      (Localization.AtPrime m) hP hd
    rw [← h1]
    change Q.under A = m
    rw [← hQj]
    exact Localization.AtPrime.under_maximalIdeal
  subst hPeq
  exact jacobson_eq_self_of_isMaximal
