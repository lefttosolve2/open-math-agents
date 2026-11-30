import OMAStatements.S_mo_341995
import Mathlib

/-!
mo-341995: the one-variable restricted Cauchy sum,
`(1 − xyt) ∑_{k ≤ m} x^k y^k t^k = 1 − (xyt)^(m+1)`
(MathOverflow question 341995, one-variable case).

Each summand is `(xyt)^k`, and the sum telescopes: by induction on `m`,
`(1 − z)(S_m + z^(m+1)) = 1 − z^(m+1) + (1 − z) z^(m+1) = 1 − z^(m+2)`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_341995.main := by
  intro x y t m
  have h : ∀ k : ℕ, x ^ k * y ^ k * t ^ k = (x * y * t) ^ k := by
    intro k
    rw [mul_pow, mul_pow]
  simp only [h]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
