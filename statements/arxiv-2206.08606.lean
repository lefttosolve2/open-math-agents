import Mathlib

/-!
# Monomials of the tensor slice determinant

Luca Sodomaco and Ettore Teixeira Turatti,
*The span of singular tuples of a tensor beyond the boundary format*, Proposition 6.3.
https://arxiv.org/abs/2206.08606

For a tensor at or beyond the boundary format, form the matrix with first row
the contraction against the first k factors, second row the last factor, and
remaining rows chosen tensor slices. Its determinant is a linear combination
of products of one variable from each factor. Every coefficient indexed by a
chosen slice in the first k factors vanishes.
-/

namespace OMA.S_arxiv_2206_08606

open scoped BigOperators

abbrev Slice {k : ℕ} (n : Fin k → ℕ) := (i : Fin k) → Fin (n i)
abbrev Coord {k : ℕ} (n : Fin k → ℕ) (d : ℕ) :=
  (Σ i : Fin k, Fin (n i)) ⊕ Fin (d + 2)

def rows {R : Type*} {d : ℕ} (a b : Fin (d + 2) → R)
    (tail : Fin d → Fin (d + 2) → R) : Matrix (Fin (d + 2)) (Fin (d + 2)) R :=
  Matrix.of (Fin.cases a (Fin.cases b tail))

noncomputable def prefixMonomial {k d : ℕ} {n : Fin k → ℕ}
    (I : Slice n) : MvPolynomial (Coord n d) ℂ :=
  ∏ i, MvPolynomial.X (Sum.inl ⟨i, I i⟩)

noncomputable def sliceMatrix {k d : ℕ} {n : Fin k → ℕ}
    (U : Slice n → Fin (d + 2) → ℂ) (chosen : Fin d → Slice n) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (MvPolynomial (Coord n d) ℂ) := by
  classical
  exact rows
    (∑ I : Slice n, prefixMonomial (d := d) I • (MvPolynomial.C (σ := Coord n d) ∘ U I))
    (fun j => MvPolynomial.X (Sum.inr j))
    (fun l => MvPolynomial.C ∘ U (chosen l))

theorem main : ∀ (k d : ℕ) (n : Fin k → ℕ),
    (∀ i, 0 < n i) → 1 + (∑ i, (n i - 1)) ≤ d + 2 →
    ∀ (U : Slice n → Fin (d + 2) → ℂ) (chosen : Fin d → Slice n),
    ∃ c : Slice n → Fin (d + 2) → ℂ,
      (∀ l j, c (chosen l) j = 0) ∧
      (sliceMatrix U chosen).det =
        ∑ I : Slice n, ∑ j : Fin (d + 2),
          MvPolynomial.C (c I j) *
            (prefixMonomial I * MvPolynomial.X (Sum.inr j) :
              MvPolynomial (Coord n d) ℂ) := by
  sorry

end OMA.S_arxiv_2206_08606
