import OMAReductions.R_OeisA114362_conjecture1_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA114362_conjecture1_R1.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hz := riemannZeta_two_mul_nat hn0
  have hne : riemannZeta (2 * (n : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have : (2 * (n : ℂ)).re = 2 * (n : ℝ) := by simp
    rw [this]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have key : riemannZeta (2 * (n : ℂ)) =
      ((((-1) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)) : ℚ) : ℂ) *
        (Real.pi : ℂ) ^ (2 * n) := by
    rw [hz]
    push_cast
    ring
  refine ⟨(-1) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ), ?_, key⟩
  intro h0
  rw [h0] at key
  simp at key
  exact hne key
