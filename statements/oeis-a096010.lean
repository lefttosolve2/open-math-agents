import Mathlib

/-! # A096010: Number of different cycles in the generalized 3x+1 problem

Source: https://oeis.org/A096010

We use the parameters of the question text, C = 2, A = C^m and B = C*n + A.
A periodic point represents its cycle. A start discovers a new cycle if it
reaches a periodic point which no smaller positive start reaches.
-/
namespace OMA.S_oeis_a096010

def step (A B s : ℕ) : ℕ := if 2 ∣ s then s / 2 else s * B + A

def newCycle (f : ℕ → ℕ) (s : ℕ) : Prop :=
  0 < s ∧ ∃ x k p : ℕ, 0 < p ∧ f^[p] x = x ∧ f^[k] s = x ∧
    ∀ r : ℕ, 0 < r → r < s → ∀ j : ℕ, f^[j] r ≠ x

theorem main : ∀ n m : ℕ, 0 < n →
    let A := 2 ^ m
    let B := 2 * n + A
    IsGreatest {s | newCycle (step A B) s} B := by sorry

end OMA.S_oeis_a096010
