import OMAStatements.S_mo_239731
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  have e : Nat.gcd (2 * b) c = Nat.gcd 2 c := Nat.Coprime.gcd_mul_right_cancel 2 hbc
  have h1 : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by rw [Nat.gcd_assoc, e]
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1, Nat.Coprime.gcd_eq_one h2, Nat.gcd_one_right]
