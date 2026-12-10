import OMAStatements.S_mse_576356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_576356.main := by
  intro x
  constructor
  · intro h
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact h.not_unit (Int.isUnit_iff.mpr (Or.inr (by norm_num)))
    have hi := h.irreducible
    have e : 4 * x ^ 2 - 1 = (2 * x - 1) * (2 * x + 1) := by ring
    rw [e] at hi
    rcases hi.isUnit_or_isUnit rfl with h1 | h1 <;>
      rcases Int.isUnit_iff.mp h1 with h2 | h2 <;> omega
  · rintro (rfl | rfl) <;> exact Int.prime_iff_natAbs_prime.mpr (by norm_num)
