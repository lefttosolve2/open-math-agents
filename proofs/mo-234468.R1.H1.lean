import OMAReductions.R_mo_234468_R1
import Mathlib

-- Step mo-234468.R1.H1: hypothesis H1 of reduction mo-234468.R1
-- Credit: @Greenwoodyy
-- n = 2 has divisor polynomial X + X^2 = X(X + 1); n = 1 gives X, which is nonzero at X = -1.

open Polynomial OMA.S_mo_234468

lemma dp1 : divisorPolynomial 1 = (X : ℚ[X]) := by simp [divisorPolynomial]
lemma dp2 : divisorPolynomial 2 = (X + X^2 : ℚ[X]) := by
  rw [divisorPolynomial, Nat.prime_two.divisors, Finset.sum_pair (by norm_num)]; simp
lemma dp3 : divisorPolynomial 3 = (X + X^3 : ℚ[X]) := by
  rw [divisorPolynomial, Nat.prime_three.divisors, Finset.sum_pair (by norm_num)]; simp

theorem OMA.solution : OMA.R_mo_234468_R1.H1 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [dp2]; exact ⟨X, by simp; ring⟩
  · intro n ⟨hn, hd⟩
    by_contra h
    have : n = 1 := by omega
    subst this
    rw [dp1] at hd
    have := map_dvd (Polynomial.evalRingHom (-1 : ℚ)) hd
    simp at this


