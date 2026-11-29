import Mathlib

/-!
# A303433: wondrous representation, right to left, of positive integer n, n >= 2.

Source: https://oeis.org/A303433
Credit: @stoyanov-x

Reading from right to left starting at 1, digit 2 replaces k by 2*k, and digit 1
replaces k by (k-1)/3 when k is 4 modulo 6.
-/

namespace OMA.S_oeis_a303433

def step (k d : ℕ) : Option ℕ :=
  if d = 2 then
    some (2 * k)
  else if d = 1 ∧ k % 6 = 4 then
    some ((k - 1) / 3)
  else
    none

def runFrom : List ℕ → ℕ → Option ℕ
  | [], k => some k
  | d :: ds, k =>
      match step k d with
      | none => none
      | some k' => runFrom ds k'

def IsWondrousRepresentation (n : ℕ) (w : List ℕ) : Prop :=
  (∀ d ∈ w, d = 1 ∨ d = 2) ∧ runFrom w.reverse 1 = some n

theorem main : ∀ n : ℕ, 2 ≤ n → ∃! w : List ℕ, IsWondrousRepresentation n w := by
  sorry

end OMA.S_oeis_a303433
