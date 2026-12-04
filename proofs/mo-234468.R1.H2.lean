import OMAReductions.R_mo_234468_R1
import Mathlib

-- Step mo-234468.R1.H2: hypothesis H2 of reduction mo-234468.R1
-- X^2 + 1 divides X + X^3 (n = 3), but not X or X + X^2 (n = 1, 2): evaluate at i.

open Polynomial OMA.S_mo_234468 in
theorem OMA.solution : OMA.R_mo_234468_R1.H2 := by
  show IsLeast {n : ℕ | admissible 1 n} 3
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · refine ⟨X, ?_⟩
    simp [divisorPolynomial, Nat.prime_three.divisors]
    ring
  · rintro n ⟨hn, hdvd⟩
    by_contra hlt
    have hmap := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
    have h := Polynomial.eval_dvd (x := Complex.I) hmap
    interval_cases n
    · simp [divisorPolynomial] at h
    · simp [divisorPolynomial, Nat.prime_two.divisors] at h
      norm_num [Complex.ext_iff] at h
