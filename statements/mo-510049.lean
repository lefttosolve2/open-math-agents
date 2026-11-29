import Mathlib

namespace OMA.S_mo_510049

private def HasIndex (m n k p : ℕ) : Prop :=
  p.Prime ∧ Nat.ModEq (2 * k) p 1 ∧
    ∃ s u : ZMod p, s ^ 2 = (n : ZMod p) ∧ 1 + s ≠ 0 ∧ u ≠ 0 ∧
      (1 + s) * u = 1 - s ∧ orderOf (u ^ m) = (p - 1) / k

/-- A specified square root of `-d` lies in a cyclotomic field exactly when
that field contains one of the two complex roots of `X² + d`. -/
private def ContainsQuadraticRoot (ζ : ℂ) (d : ℕ) : Prop :=
  ∃ z : ℂ, z ∈ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) ∧ z ^ 2 = -(d : ℂ)

/-- The concluding conjecture of MathOverflow 510049. Here `d` is the
squarefree part of `n - 1`, and `ζ` is a primitive `(2*k)`-th root of unity.
The order equality expresses index `k` in the multiplicative group. -/
theorem main :
    ∀ (m n k d : ℕ) (ζ : ℂ),
      Odd m → ¬ 3 ∣ m → 1 < n → 0 < k →
      Squarefree d → (∃ a : ℕ, n - 1 = d * a ^ 2) → IsPrimitiveRoot ζ (2 * k) →
      (Set.Infinite {p : ℕ | HasIndex m n k p} ↔
        ¬ (Odd k ∧ ContainsQuadraticRoot ζ d)) := by
  sorry

end OMA.S_mo_510049
