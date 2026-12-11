import Mathlib

/-!
# Rank-one tests for cross quadratic bisectional curvature

Lei Ni and Fangyang Zheng,
*Kähler manifolds and cross quadratic bisectional curvature*, Corollary 2.5.
https://arxiv.org/abs/1903.02701

In a unitary frame, rank-at-most-one maps are precisely the outer products
of two vectors, including the zero map. The CQB form on such a map is the
squared norm of the first vector times the Ricci form on the second, minus
their bisectional curvature. Consequently the two nonnegativity tests are
equivalent, and positivity gives a strict inequality on nonzero vectors.
-/

namespace OMA.S_arxiv_1903_02701

open scoped BigOperators ComplexConjugate

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℂ

def ricci {n : ℕ} (R : Tensor n) (j k : Fin n) : ℂ := ∑ i, R i i j k

def cqb {n : ℕ} (R : Tensor n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((∑ i, ∑ j, ∑ k, ricci R j k * A i j * conj (A i k)) -
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * A i k * conj (A j l))).re

def bisectionalDefect {n : ℕ} (R : Tensor n) (X Y : Fin n → ℂ) : ℝ :=
  (∑ i, Complex.normSq (X i)) * (∑ j, ∑ k, ricci R j k * Y j * conj (Y k)).re -
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * X i * conj (X j) * Y k * conj (Y l)).re

def rankAtMostOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ X Y : Fin n → ℂ, A = Matrix.vecMulVec X Y

theorem main : ∀ (n : ℕ) (R : Tensor n),
    ((∀ A, rankAtMostOne A → 0 ≤ cqb R A) ↔
      ∀ X Y, 0 ≤ bisectionalDefect R X Y) ∧
    ((∀ A, rankAtMostOne A → A ≠ 0 → 0 < cqb R A) →
      ∀ X Y, X ≠ 0 → Y ≠ 0 → 0 < bisectionalDefect R X Y) := by
  sorry

end OMA.S_arxiv_1903_02701
