import Mathlib

namespace OMA.S_mo_511509

/-- The entry support of a matrix. -/
noncomputable def support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun (i, j) => A i j ≠ 0)

/-- The entrywise one-norm divided by the Frobenius norm of `P - Q`
is at most the square root of its entry support size. In particular,
for two coordinate projections the support is bounded by the sum of
their ranks. The denominator-free form includes the zero difference. -/
theorem main :
    (∀ (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℝ),
      let d := P - Q
      (∑ ij : Fin n × Fin n, |d ij.1 ij.2|) ≤
        Real.sqrt (support d).card * Real.sqrt (∑ ij : Fin n × Fin n, (d ij.1 ij.2)^2)) ∧
    (∀ (n : ℕ) (s t : Finset (Fin n)),
      let P := Matrix.diagonal (fun i => if i ∈ s then (1 : ℝ) else 0)
      let Q := Matrix.diagonal (fun i => if i ∈ t then (1 : ℝ) else 0)
      (support (P - Q)).card ≤ s.card + t.card) := by
  sorry

end OMA.S_mo_511509
