import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1
import Mathlib

/-!
The three quadratic families are `(10 q) ^ 2 + 1`, `(10 q + 4) ^ 2 + 1` and `(10 q + 6) ^ 2 + 1`.
So a prime value at some `q ≥ a + 1` gives an `n > a` with `n ^ 2 + 1` prime, and a set of
naturals with elements above every bound is infinite.
-/

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q, hq, hp⟩ := h (a + 1)
  rcases hp with hp | hp | hp
  · refine ⟨10 * q, ?_, by omega⟩
    have e : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    show Prime ((10 * q) ^ 2 + 1)
    rw [e]
    exact hp.prime
  · refine ⟨10 * q + 4, ?_, by omega⟩
    have e : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    show Prime ((10 * q + 4) ^ 2 + 1)
    rw [e]
    exact hp.prime
  · refine ⟨10 * q + 6, ?_, by omega⟩
    have e : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    show Prime ((10 * q + 6) ^ 2 + 1)
    rw [e]
    exact hp.prime
