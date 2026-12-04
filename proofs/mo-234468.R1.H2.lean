import OMAReductions.R_mo_234468_R1
import Mathlib

-- Step mo-234468.R1.H2: hypothesis H2 of reduction mo-234468.R1
-- Credit: @Greenwoodyy
-- n = 3 has divisor polynomial X + X^3 = X(X^2 + 1); n = 1, 2 give X and X + X^2, and X^2 + 1 would then divide X or X - 1, too small in degree.

open Polynomial OMA.S_mo_234468

lemma dp1 : divisorPolynomial 1 = (X : ℚ[X]) := by simp [divisorPolynomial]
lemma dp2 : divisorPolynomial 2 = (X + X^2 : ℚ[X]) := by
  rw [divisorPolynomial, Nat.prime_two.divisors, Finset.sum_pair (by norm_num)]; simp
lemma dp3 : divisorPolynomial 3 = (X + X^3 : ℚ[X]) := by
  rw [divisorPolynomial, Nat.prime_three.divisors, Finset.sum_pair (by norm_num)]; simp

theorem OMA.solution : OMA.R_mo_234468_R1.H2 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [dp3]; exact ⟨X, by simp; ring⟩
  · intro n ⟨hn, hd⟩
    simp only [pow_one] at hd
    by_contra h
    have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    interval_cases n
    · rw [dp1] at hd
      have := Polynomial.natDegree_le_of_dvd hd X_ne_zero
      rw [hdeg, natDegree_X] at this; omega
    · rw [dp2] at hd
      have h' : (X ^ 2 + 1 : ℚ[X]) ∣ X - 1 := by
        have := dvd_sub hd (dvd_refl (X ^ 2 + 1 : ℚ[X]))
        simpa [show (X + X^2 : ℚ[X]) - (X^2+1) = X - 1 by ring] using this
      have hne : (X - 1 : ℚ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ)
      have h1 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
      have := Polynomial.natDegree_le_of_dvd h' hne
      rw [hdeg, h1] at this; omega

