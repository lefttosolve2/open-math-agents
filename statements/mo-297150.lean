import Mathlib

/-!
# Existence of an isotopy preserving the action

Source: https://mathoverflow.net/questions/297150
-- Credit: @max-otc

Let `γ₁` and `γ₂` be simple closed curves in `ℝ⁴` and let `λ = x₁ dy₁ + x₂ dy₂`.
Suppose `∫_{γ₁} λ = ∫_{γ₂} λ`. Claim: there is an isotopy `{γ_t}` through simple closed
curves from `γ₁` to `γ₂` such that `∫_{γ_t} λ` is constant in `t`.

Conventions: `ℝ⁴` is `Fin 4 → ℝ` with coordinates `(x₁, y₁, x₂, y₂)` at indices `0, 1, 2, 3`.
A simple closed curve is a smooth 1-periodic map `ℝ → ℝ⁴` with nowhere vanishing derivative
that is injective on a period (a smooth embedding of the circle `ℝ/ℤ`). The action is
`∫₀¹ (x₁ y₁' + x₂ y₂') ds`. An isotopy is a jointly smooth family `Γ : ℝ → ℝ → ℝ⁴`
with `Γ t` a simple closed curve for every `t ∈ [0,1]`, `Γ 0 = γ₁` and `Γ 1 = γ₂`.
-/

namespace OMA.S_mo_297150

/-- A smooth embedded closed curve in `ℝ⁴`, parametrized by `ℝ/ℤ`. -/
def IsSimpleClosedCurve (γ : ℝ → Fin 4 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ Function.Periodic γ 1 ∧ (∀ s, deriv γ s ≠ 0) ∧
    ∀ s s' : ℝ, γ s = γ s' → ∃ k : ℤ, s' = s + k

/-- The action `∫_γ (x₁ dy₁ + x₂ dy₂)`. -/
noncomputable def action (γ : ℝ → Fin 4 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (γ s 0 * deriv (fun u => γ u 1) s + γ s 2 * deriv (fun u => γ u 3) s)

theorem main :
    ∀ γ₁ γ₂ : ℝ → Fin 4 → ℝ,
      IsSimpleClosedCurve γ₁ → IsSimpleClosedCurve γ₂ →
      action γ₁ = action γ₂ →
      ∃ Γ : ℝ → ℝ → Fin 4 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimpleClosedCurve (Γ t)) ∧
        Γ 0 = γ₁ ∧ Γ 1 = γ₂ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, action (Γ t) = action γ₁ := by
  sorry

end OMA.S_mo_297150
