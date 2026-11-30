import OMAStatements.S_mo_201564
import Mathlib

/-!
# `1 - x^n` is unbounded below for `x > 1`

Powers of `x > 1` are unbounded: pick `n` with `1 - M < x^n`; then `x^(n+1) ≥ x^n` as well, and
`n + 1 ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 - M) hx
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have hpos : 0 < x ^ n := pow_pos (by linarith) n
  have h1 : x ^ n ≤ x ^ (n + 1) := by
    rw [pow_succ]
    nlinarith
  rw [pow_zero]
  linarith
