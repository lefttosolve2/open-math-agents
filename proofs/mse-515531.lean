import OMAStatements.S_mse_515531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_515531.main := by
  rintro ⟨m, n, hm, hn, h⟩
  have h1 : m < n := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_left hc 2
    omega
  have h2 : n < m + 1 := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_left hc 2
    have e : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  omega
