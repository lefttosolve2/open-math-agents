import OMAStatements.S_mo_368110
import Mathlib

/-! `φ(p) = p - 1` for a prime `p` (Mathlib's `Nat.totient_prime`). -/

theorem OMA.solution : type_of% @OMA.S_mo_368110.main := by
  intro p hp
  rw [Nat.totient_prime hp]
