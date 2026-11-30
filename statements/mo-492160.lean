import Mathlib

/-!
# Probability densities of real antisymmetric L² wave functions

https://mathoverflow.net/questions/492160

For arbitrary particle number and spatial dimension, the L² densities are exactly the
nonnegative, normalized, permutation-invariant densities that vanish on collisions.
The normalization integral can use Lebesgue measure or its restriction to a domain.
-/

open MeasureTheory

namespace OMA.S_mo_492160

theorem main :
    ∀ (n d : ℕ) (μ : Measure (Fin n → Fin d → ℝ)) (ρ : (Fin n → Fin d → ℝ) → ℝ),
    (∃ ψ : (Fin n → Fin d → ℝ) → ℝ, MemLp ψ 2 μ ∧
      (∀ (σ : Equiv.Perm (Fin n)) x, ψ (x ∘ σ) = ((σ.sign : ℤ) : ℝ) * ψ x) ∧
      (∫ x, ψ x ^ 2 ∂μ) ≠ 0 ∧
      (∀ x, ρ x = ψ x ^ 2 / (∫ y, ψ y ^ 2 ∂μ))) ↔
    ((∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x ∂μ) = 1 ∧
      (∀ (σ : Equiv.Perm (Fin n)) x, ρ (x ∘ σ) = ρ x) ∧
      (∀ x i j, i ≠ j → x i = x j → ρ x = 0)) := by
  sorry

end OMA.S_mo_492160
