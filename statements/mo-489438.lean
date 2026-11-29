import Mathlib

/-!
# An entrywise lower bound on the least singular value

Source: https://mathoverflow.net/questions/489438

For an upper triangular matrix the numerator is the product of the
absolute diagonal entries. The denominator is one plus the sum of
Euclidean column norms of the adjugate. The inequality on arbitrary
vectors gives the claimed bound by the variational characterization
of the least singular value.
-/

namespace OMA.S_mo_489438
open scoped Matrix

noncomputable def cofactorColumnSum {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ j, ‖WithLp.toLp 2 (fun i => T.adjugate i j)‖

theorem main : ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ),
    (∀ i j, j < i → T i j = 0) →
    ∀ x : EuclideanSpace ℂ (Fin n),
      ((∏ i, ‖T i i‖) / (1 + cofactorColumnSum T)) * ‖x‖ ≤
        ‖WithLp.toLp 2 (T *ᵥ x.ofLp)‖ := by
  sorry

end OMA.S_mo_489438
