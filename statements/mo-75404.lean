import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Counting supported permutation matrices in a 0,1,2 matrix

Source: MathOverflow question 75404 (https://mathoverflow.net/questions/75404).
For a square matrix with common row and column sums, adding the number of
ones to the permanent before dividing by 2ⁿ gives a lower bound on the
number of supported permutations. Independently, the exponent n in the
basic denominator can be reduced to min(n, number of twos).
-/

namespace OMA.S_mo_75404

open Finset Equiv

def supported {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun σ ↦ ∀ j, M (σ j) j ≠ 0

def entries {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) :
    Finset (Fin n × Fin n) :=
  univ.filter fun ij ↦ M ij.1 ij.2 = k

theorem main :
    ∀ (n c : ℕ) (M : Matrix (Fin n) (Fin n) ℕ),
      (∀ i j, M i j ≤ 2) → (∀ i, ∑ j, M i j = c) → (∀ j, ∑ i, M i j = c) →
      (M.permanent + (entries M 1).card ≤ 2 ^ n * (supported M).card) ∧
      (M.permanent ≤ 2 ^ min n (entries M 2).card * (supported M).card) := by
  sorry

end OMA.S_mo_75404
