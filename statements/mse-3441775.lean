import Mathlib

/-!
# h(0) = 0, h(2k) = h(k), h(2k+1) = 1 + h(k): 0 ≤ h(n) ≤ n

The question (part b) asks to prove by induction that `0 ≤ h(n) ≤ n` for all `n ∈ ℕ₀`, where `h(0) = 0`, `h(2k) = h(k)` for `k ≥ 1` and `h(2k+1) = 1 + h(k)`.
Formalized here for `h : ℕ → ℕ` (so `0 ≤ h(n)` is automatic): `h(n) ≤ n` for every `n`.

Source: https://math.stackexchange.com/questions/3441775
-/

namespace OMA.S_mse_3441775

theorem main : ∀ h : ℕ → ℕ, h 0 = 0 → (∀ k, 1 ≤ k → h (2 * k) = h k) → (∀ k, h (2 * k + 1) = 1 + h k) → ∀ n, h n ≤ n := by
  sorry

end OMA.S_mse_3441775
