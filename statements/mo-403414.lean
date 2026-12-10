import Mathlib

namespace OMA.S_mo_403414

/-!
MathOverflow 403414: Putnam 2020 inequality for complex numbers in the unit circle
https://mathoverflow.net/questions/403414

For any `n` complex numbers `z₁, …, zₙ` with `‖zᵢ‖ ≤ 1`,
`‖(∑ i, zᵢ) - n‖ ≥ ‖(∏ i, zᵢ) - 1‖`.
-/

theorem main :
    ∀ (n : ℕ) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ ≤ 1) →
      ‖(∏ i : Fin n, z i) - 1‖ ≤ ‖(∑ i : Fin n, z i) - (n : ℂ)‖ := by
  sorry

end OMA.S_mo_403414
