import Mathlib

theorem main : ∀ (φ p t : ℝ), 0 < φ → 0 < p → p < 1 → 0 ≤ t → t ≤ 1 →
    ∫ s in t..1, (1 / (∫ x in (0:ℝ)..1, x ^ (1 + s * φ - 1) * (1 - x) ^ (1 + φ * (1 - s) - 1))) * p ^ (s * φ) * (1 - p) ^ (φ * (1 - s))
    = ∫ x in (0:ℝ)..p, x ^ (t * φ - 1) * (1 - x) ^ (1 + φ * (1 - t) - 1) := by sorry