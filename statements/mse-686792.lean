import Mathlib

/-!
# d/(1 + d) is a metric whenever d is

The question: show `ρ(x, y) = d(x, y)/(1 + d(x, y))` is a metric on `X`; the asker has positivity and symmetry and needs the triangle inequality. Stated for any metric space, the Euclidean one included, with all four properties. With `a = d(x, p)`, `b = d(p, y)`, `c = d(x, y) ≤ a + b`, cross-multiplying leaves `(a + b − c) + 2ab + abc ≥ 0`.

Source: https://math.stackexchange.com/questions/686792
-/

namespace OMA.S_mse_686792

theorem main : ∀ (X : Type) [MetricSpace X], (∀ x y : X, 0 ≤ dist x y / (1 + dist x y)) ∧ (∀ x y : X, dist x y / (1 + dist x y) = 0 ↔ x = y) ∧ (∀ x y : X, dist x y / (1 + dist x y) = dist y x / (1 + dist y x)) ∧ (∀ x y p : X, dist x y / (1 + dist x y) ≤ dist x p / (1 + dist x p) + dist p y / (1 + dist p y)) := by
  sorry

end OMA.S_mse_686792
