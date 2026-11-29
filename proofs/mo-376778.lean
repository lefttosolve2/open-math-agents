import OMAStatements.S_mo_376778
import Mathlib

open OMA.S_mo_376778

namespace OMA.P_mo_376778

lemma cass (m : ℕ) :
    (Nat.fib (2 * m + 1) : ℤ) ^ 2 + (Nat.fib (2 * m + 1) : ℤ) * (Nat.fib (2 * m + 2) : ℤ)
      - (Nat.fib (2 * m + 2) : ℤ) ^ 2 = 1 := by
  induction m with
  | zero => simp [Nat.fib_two]
  | succ k ih =>
    have f3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have f4 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have e1 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 3) := by congr 1
    have e2 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 4) := by congr 1
    rw [e1, e2]
    have g4 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 1) + 2 * Nat.fib (2 * k + 2) := by omega
    rw [g4, f3]
    push_cast
    linear_combination ih

end OMA.P_mo_376778

open OMA.P_mo_376778 in
theorem OMA.solution : type_of% @OMA.S_mo_376778.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc := cass m
  have f3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
  have f4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
  have f5 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := Nat.fib_add_two
  have e0 : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m + 2) := by congr 1
  have e1 : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 3) := by congr 1
  have e2 : Nat.fib (2 * (m + 1) + 2) = Nat.fib (2 * m + 4) := by congr 1
  have e3 : Nat.fib (2 * (m + 1) + 3) = Nat.fib (2 * m + 5) := by congr 1
  have e4 : Nat.fib (2 * (m + 1) - 1) = Nat.fib (2 * m + 1) := by
    congr 1
  rw [e0, e1, e2, e3, e4]
  have g4 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 1) + 2 * Nat.fib (2 * m + 2) := by omega
  have g5 : Nat.fib (2 * m + 5) = 2 * Nat.fib (2 * m + 1) + 3 * Nat.fib (2 * m + 2) := by omega
  rw [g4, g5, f3]
  push_cast
  constructor
  · linear_combination (-1 : ℤ) * hc
  · linear_combination (-1 : ℤ) * hc
