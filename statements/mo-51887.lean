import Mathlib

namespace OMA.S_mo_51887

/-!
MathOverflow 51887: Non-diagonalizable doubly stochastic matrices
https://mathoverflow.net/questions/51887

A real `n × n` matrix is doubly stochastic if all its entries are non-negative and every
row and every column sums to `1`.
1. Every `2 × 2` doubly stochastic matrix is diagonalizable over `ℂ`.
2. For every `n ≥ 3`, there exists an explicit `n × n` doubly stochastic matrix that is
   not diagonalizable over `ℂ`.
-/

def IsDoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
  (∀ i, ∑ j : Fin n, A i j = 1) ∧
  (∀ j, ∑ i : Fin n, A i j = 1)

def IsDiagonalizableOverC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ),
    A.map (algebraMap ℝ ℂ) = P.val * Matrix.diagonal d * P.inv

theorem main :
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsDoublyStochastic A → IsDiagonalizableOverC A) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A ∧ ¬ IsDiagonalizableOverC A) := by
  sorry

end OMA.S_mo_51887
