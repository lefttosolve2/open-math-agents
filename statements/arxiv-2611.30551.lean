import Mathlib

/-!
# A Hamming-weight criterion for minimal linear codes

Source: https://arxiv.org/abs/2611.30551, Lemma 2.1, by Wen Ma.

The criterion compares the smallest and largest nonzero weights
after clearing the positive denominators. A code is minimal
when a word supported on the support of a nonzero codeword is
a scalar multiple of that codeword.
-/

namespace OMA.S_arxiv_2611_30551

def weight {q : Type} [Zero q] [DecidableEq q] {n : ℕ} (v : Fin n → q) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def MinimalCode {q : Type} [Field q] {n : ℕ} (C : Submodule q (Fin n → q)) : Prop :=
  ∀ u ∈ C, u ≠ 0 → ∀ v ∈ C, (∀ i, u i = 0 → v i = 0) → ∃ c : q, v = c • u

theorem main :
    ∀ (q : Type) [Field q] [Fintype q] [DecidableEq q]
      (n : ℕ) (C : Submodule q (Fin n → q)) (lo hi : ℕ),
      (∀ c ∈ C, c ≠ 0 → lo ≤ weight c ∧ weight c ≤ hi) →
      (Fintype.card q - 1) * hi < Fintype.card q * lo → MinimalCode C := by
  sorry

end OMA.S_arxiv_2611_30551