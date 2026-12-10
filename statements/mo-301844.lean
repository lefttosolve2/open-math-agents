import Mathlib

namespace OMA.S_mo_301844

/-!
MathOverflow 301844: A strengthening of the Cauchy-Schwarz inequality
https://mathoverflow.net/questions/301844

For any `v, w ∈ ℝ^n`, writing `v²` and `w²` for the entrywise squares,
`‖v²‖ ‖w²‖ - ⟨v², w²⟩ ≤ ‖v‖² ‖w‖² - ⟨v, w⟩²`.
-/

theorem main :
    ∀ (n : ℕ) (v w : Fin n → ℝ),
      Real.sqrt (∑ i : Fin n, (v i) ^ 4) * Real.sqrt (∑ i : Fin n, (w i) ^ 4) -
        ∑ i : Fin n, (v i) ^ 2 * (w i) ^ 2 ≤
      (∑ i : Fin n, (v i) ^ 2) * (∑ i : Fin n, (w i) ^ 2) -
        (∑ i : Fin n, v i * w i) ^ 2 := by
  sorry

end OMA.S_mo_301844
