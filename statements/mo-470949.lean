import Mathlib

/-!
# Random matrix with power law decay in eigenvalues

Source: https://mathoverflow.net/questions/470949
Credit: @marcusbuffett
-/

namespace OMA.S_mo_470949

open scoped BigOperators

/-- A finite random matrix ensemble can be sampled by choosing independent
fair bits, one for each eigenvalue. Every sample has a decreasing spectrum
uniformly comparable to the prescribed power law. -/
theorem main : ∀ (α : ℝ), 0 < α → ∀ n : ℕ,
    ∃ (sample : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ)
      (spectrum : (Fin n → Bool) → Fin n → ℝ),
      Function.Injective sample ∧
      ∀ bits, (sample bits).PosSemidef ∧ StrictAnti (spectrum bits) ∧
        (sample bits).charpoly = ∏ i, (Polynomial.X - Polynomial.C (spectrum bits i)) ∧
        ∀ i, (2 : ℝ) ^ (-α) * ((i.val : ℝ) + 1) ^ (-α) ≤ spectrum bits i ∧
          spectrum bits i ≤ ((i.val : ℝ) + 1) ^ (-α) := by sorry

end OMA.S_mo_470949
