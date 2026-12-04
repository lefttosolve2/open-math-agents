import OMAReductions.R_mo_234468_R1
import Mathlib

-- Step mo-234468.R1.H1: hypothesis H1 of reduction mo-234468.R1
-- X + 1 divides X + X^2 (n = 2), but not X (n = 1): evaluate at -1.

open Polynomial OMA.S_mo_234468 in
theorem OMA.solution : OMA.R_mo_234468_R1.H1 := by
  show IsLeast {n : ℕ | admissible 0 n} 2
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · refine ⟨X, ?_⟩
    simp [divisorPolynomial, Nat.prime_two.divisors]
    ring
  · rintro n ⟨hn, hdvd⟩
    by_contra hlt
    have : n = 1 := by omega
    subst this
    have h := Polynomial.eval_dvd (x := (-1 : ℚ)) hdvd
    simp [divisorPolynomial] at h
