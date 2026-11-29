import Mathlib

/-!
# Tensor-stable copositivity

Source: MathOverflow question 186503 (https://mathoverflow.net/questions/186503).
If all positive tensor powers of a symmetric real matrix are copositive,
then the matrix is positive semidefinite or entrywise nonnegative.
The bilinear form is written out explicitly so that both quadratic-form
conditions and the repeated Kronecker products use the same convention.
-/

namespace OMA.S_mo_186503

open Finset

abbrev Index (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin n × Index n k

instance indexFintype (n : ℕ) : (k : ℕ) → Fintype (Index n k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := indexFintype n k
    inferInstanceAs (Fintype (Fin n × Index n k))

def kron {I J : Type*} (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    Matrix (I × J) (I × J) ℝ :=
  fun i j ↦ A i.1 j.1 * B i.2 j.2

noncomputable def tensorPower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → Matrix (Index n k) (Index n k) ℝ
  | 0 => fun _ _ ↦ 1
  | k+1 => kron A (tensorPower A k)

noncomputable def form {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x y : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

def copositive {I : Type*} [Fintype I] (A : Matrix I I ℝ) : Prop :=
  ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ form A x x

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, A i j = A j i) →
      (∀ k : ℕ, 0 < k → copositive (tensorPower A k)) →
      (∀ x : Fin n → ℝ, 0 ≤ form A x x) ∨ (∀ i j, 0 ≤ A i j) := by
  sorry

end OMA.S_mo_186503
