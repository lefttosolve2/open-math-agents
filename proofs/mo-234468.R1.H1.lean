import OMAReductions.R_mo_234468_R1

/-!
Proof of `H1` for `mo-234468.R1`.
-/

open Polynomial

theorem OMA.solution : OMA.R_mo_234468_R1.H1 := by
  refine ⟨⟨by decide, ?_⟩, fun n hn => ?_⟩
  · have hdiv : Nat.divisors 2 = {1, 2} := by decide
    have hpoly : OMA.S_mo_234468.divisorPolynomial 2 = X * (X ^ (2 ^ 0) + 1) := by
      unfold OMA.S_mo_234468.divisorPolynomial
      rw [hdiv, Finset.sum_pair (by decide)]
      ring
    rw [hpoly]
    exact dvd_mul_left _ _
  · by_contra! hlt
    have hn1 : n = 1 := by omega
    subst hn1
    rcases hn.2 with ⟨q, hq⟩
    have hdiv : Nat.divisors 1 = {1} := by decide
    have hpoly : OMA.S_mo_234468.divisorPolynomial 1 = X := by
      unfold OMA.S_mo_234468.divisorPolynomial
      rw [hdiv, Finset.sum_singleton, pow_one]
    rw [hpoly] at hq
    have hev := congr_arg (eval (-1 : ℚ)) hq
    simp at hev
