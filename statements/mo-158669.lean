import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Finding the largest gap between positive eigenvalues of a sparse symmetric matrix

Source: https://mathoverflow.net/questions/158669 (user47459).

A row stores a finite set of column indices and the weights at those positions.
Repeated sparse matrix-vector products on coordinate vectors give power traces;
Newton identities turn those traces into a characteristic polynomial. Sorting its
positive roots with multiplicity gives every eligible gap, including the largest
among any requested number of smallest positive eigenvalues. Index zero refers
to the first positive eigenvalue; fewer than two eligible values give no gap.
The polynomial route is an exact-arithmetic reference algorithm. For large
numerical problems inertia-based spectrum slicing or sparse Lanczos can be used
to produce enclosing intervals. A uniform eigenvalue error also gives a
quantitative certificate for gaps that are close or tied.
-/

namespace OMA.S_mo_158669

structure Sparse (n : ℕ) where
  support : Fin n → Finset (Fin n)
  entry : Fin n → Fin n → ℝ

noncomputable def Sparse.matrix {n : ℕ} (A : Sparse n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ∈ A.support i then A.entry i j else 0

noncomputable def Sparse.apply {n : ℕ} (A : Sparse n) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ A.support i, A.entry i j * v j

/-- Compute each column independently; only running vectors and scalar moments are needed. -/
noncomputable def Sparse.moment {n : ℕ} (A : Sparse n) (k : ℕ) : ℝ :=
  ∑ i, (A.apply^[k] (Pi.single i 1)) i

private def parts (k : ℕ) := (Finset.antidiagonal k).filter (fun p => p.1 < k)

/-- Recursive reconstruction of the elementary symmetric values. -/
noncomputable def newton (m : ℕ → ℝ) : (k : ℕ) → ℝ
  | 0 => 1
  | k+1 =>
      (-1) ^ (k+2) / ((k+1 : ℕ) : ℝ) *
        ∑ a : ↥(parts (k+1)), (-1) ^ a.val.1 * newton m a.val.1 * m a.val.2
termination_by k => k
decreasing_by exact (Finset.mem_filter.mp a.property).2

noncomputable def reconstruct (n : ℕ) (m : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1)^j * (Polynomial.C (newton m j) * Polynomial.X^(n-j))

noncomputable def positives (p : Polynomial ℝ) : List ℝ :=
  (p.roots.filter (0 < ·)).sort (· ≤ ·)

noncomputable def gap (xs : List ℝ) (i : ℕ) := xs[i+1]! - xs[i]!
noncomputable def best (xs : List ℝ) : Option ℕ :=
  (List.range (xs.length-1)).argmax (gap xs)

theorem main :
    (∀ n (A : Sparse n) (h : A.matrix.IsHermitian),
      reconstruct n A.moment = A.matrix.charpoly ∧
      ∀ cap, best ((positives (reconstruct n A.moment)).take cap) =
        best ((((Finset.univ.val.map h.eigenvalues).filter (0 < ·)).sort (· ≤ ·)).take cap)) ∧
    (∀ (xs : List ℝ), (best xs = none ↔ xs.length < 2) ∧
      ∀ i, best xs = some i →
        i+1 < xs.length ∧ ∀ j, j+1 < xs.length → gap xs j ≤ gap xs i) ∧
    (∀ (xs ys : List ℝ) (ε : ℝ) (i : ℕ), xs.length = ys.length →
      (∀ j, j < xs.length → |xs[j]! - ys[j]!| ≤ ε) → best ys = some i →
      ∀ j, j+1 < xs.length → gap xs j ≤ gap xs i + 4*ε) := by
  sorry

end OMA.S_mo_158669
