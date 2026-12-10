import Mathlib

namespace OMA.S_mo_416836

/-- Heine–Borel Theorem for Euclidean space `ℝⁿ`: a subset of `Fin n → ℝ` is compact if and only
if it is closed and bounded. -/
theorem main :
    ∀ {n : ℕ} (s : Set (Fin n → ℝ)),
      IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s := by
  sorry

end OMA.S_mo_416836
