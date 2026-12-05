import OMAStatements.S_mo_239731
import Mathlib

/-!
Since b is coprime to c, gcd (2b) c = gcd 2 c; associativity of gcd gives the first claim, and
when gcd 2 c = 1 the value is gcd a 1 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  have h2 : Nat.gcd (2 * b) c = Nat.gcd 2 c := Nat.Coprime.gcd_mul_right_cancel 2 hbc
  have h : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, h2]
  refine ⟨h, fun h2c => ?_⟩
  rw [h, Nat.Coprime.gcd_eq_one h2c, Nat.gcd_one_right]
