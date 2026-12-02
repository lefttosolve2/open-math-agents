import Mathlib

namespace OMA.S_mo_218553

open scoped ENNReal

theorem main :
    ∀ (r p : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ p)], r < p → p < ⊤ →
    ∀ (M : Submodule ℝ (lp (fun _ : ℕ => ℝ) r)),
      IsClosed (M : Set (lp (fun _ : ℕ => ℝ) r)) →
    ∀ (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] (lp (fun _ : ℕ => ℝ) r ⧸ M)),
      IsCompactOperator T := by
  sorry

end OMA.S_mo_218553
