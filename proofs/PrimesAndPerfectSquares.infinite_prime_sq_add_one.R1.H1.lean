import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1
import Mathlib

/-! `(10q)^2 + 1 = 100q^2 + 1`, `(10q+4)^2 + 1 = 100q^2 + 80q + 17` and
`(10q+6)^2 + 1 = 100q^2 + 120q + 37`, so each `q ≥ M` from the hypothesis gives some `n ≥ 10 M`
with `n^2 + 1` prime; the set is unbounded, hence infinite. -/

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨q, hq, h3⟩ := h (a + 1)
  rcases h3 with hp | hp | hp
  · refine ⟨10 * q, ?_, by omega⟩
    show Prime ((10 * q) ^ 2 + 1)
    have e : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    rw [e]; exact Nat.prime_iff.mp hp
  · refine ⟨10 * q + 4, ?_, by omega⟩
    show Prime ((10 * q + 4) ^ 2 + 1)
    have e : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    rw [e]; exact Nat.prime_iff.mp hp
  · refine ⟨10 * q + 6, ?_, by omega⟩
    show Prime ((10 * q + 6) ^ 2 + 1)
    have e : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    rw [e]; exact Nat.prime_iff.mp hp
