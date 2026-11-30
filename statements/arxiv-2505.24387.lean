import Mathlib

/-!
# Least eigenvalue of the symmetric annulus interaction matrix

Angela Pistoia, Giuseppe Mario Rago, and Giusi Vaira, *Multi-bubble solutions
for the Brezis-Nirenberg problem in four dimensions*, Section 4.2, the
least-eigenvalue claim preceding (4.40).
https://arxiv.org/abs/2505.24387

The annulus interaction matrix is symmetric with negative off-diagonal entries
and constant row sum. That sum, the Robin value minus the sum of the Green
values in the first row, is its least eigenvalue and has a one-dimensional
eigenspace spanned by the constant vector.
-/

namespace OMA.S_arxiv_2505_24387

theorem main : ∀ (k : ℕ) (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
    A.IsSymm →
    (∀ i j, i ≠ j → A i j < 0) →
    (∀ i, ∑ j, A i j = ∑ j, A 0 j) →
    let s := ∑ j, A 0 j
    A.mulVec (fun _ => 1) = (fun _ => s) ∧
    ∀ (eigenvalue : ℝ) (v : Fin (k + 1) → ℝ), v ≠ 0 →
      A.mulVec v = (fun i => eigenvalue * v i) →
      s ≤ eigenvalue ∧ (eigenvalue = s → ∃ c : ℝ, v = fun _ => c) := by
  sorry

end OMA.S_arxiv_2505_24387
