import Mathlib

/-!
A real matrix is similar to a real symmetric matrix exactly when it is
diagonalizable over the reals. For a pentadiagonal matrix, positivity of all
opposite off-diagonal entry products in the band does not suffice, even when
arbitrary real invertible changes of basis are allowed.

Source: https://mathoverflow.net/questions/346962
-/

namespace OMA.S_mo_346962

open Matrix

def symmetrizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (S : Matrix (Fin n) (Fin n) ℝ),
    S.IsSymm ∧ A = P.val * S * P.inv

def realDiagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (d : Fin n → ℝ),
    A = P.val * diagonal d * P.inv

theorem main :
    (∀ n (A : Matrix (Fin n) (Fin n) ℝ), symmetrizable A ↔ realDiagonalizable A) ∧
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 2 < Nat.dist i.val j.val → A i j = 0) ∧
      (∀ i j, i ≠ j → Nat.dist i.val j.val ≤ 2 → 0 < A i j * A j i) ∧
      ¬ symmetrizable A) := by sorry

end OMA.S_mo_346962
