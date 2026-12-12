import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3
import Mathlib

/-!
# Dyadic Precision Power-Lifting Reduction for Jacobsthal's Function (`Erdos687.maier_pomerance.R3.H2.R1`)

We deepen `OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3.H2` (the integer binary-logarithm
core of the Maier–Pomerance conjecture on Jacobsthal's function,
`Y(x)^k ≤ C^k x^k (Nat.log 2 x)^(2k + 1)`) via exact `k₁ ≤ k₂` power-lifting monotonicity:

1. **Power-Lifting Precision Monotonicity & Binary-Log Lower Bound (`H1`)**:
   - for every `0 < k₁ ≤ k₂`, `C N : ℕ`, and `f : ℕ → ℕ`, if
     `∀ x ≥ N, f x ^ k₂ ≤ C ^ k₂ * x ^ k₂ * Nat.log 2 x ^ (2 * k₂ + 1)`, then
     `∀ x ≥ max N 2, f x ^ k₁ ≤ C ^ k₁ * x ^ k₁ * Nat.log 2 x ^ (2 * k₁ + 1)`
     (raising the `k₁`-inequality to the `k₂`-th power and cancelling via `Nat.pow_le_pow_iff_left`);
   - for every `x ≥ 2`, `1 ≤ Nat.log 2 x` and `2 ^ Nat.log 2 x ≤ x < 2 ^ (Nat.log 2 x + 1)`.
2. **Dyadic-Precision Maier–Pomerance Core (`H2`)**: restricts the precision exponent strictly
   to powers of two `k = 2 ^ m`.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1

/-- Exact `k₁ ≤ k₂` power-lifting monotonicity and binary-logarithm dyadic bracket for `x ≥ 2`. -/
def H1 : Prop :=
  (∀ (k₁ k₂ C N : ℕ) (f : ℕ → ℕ), 0 < k₁ → k₁ ≤ k₂ →
    (∀ x : ℕ, N ≤ x → f x ^ k₂ ≤ C ^ k₂ * x ^ k₂ * Nat.log 2 x ^ (2 * k₂ + 1)) →
    ∀ x : ℕ, max N 2 ≤ x →
      f x ^ k₁ ≤ C ^ k₁ * x ^ k₁ * Nat.log 2 x ^ (2 * k₁ + 1)) ∧
  (∀ x : ℕ, 2 ≤ x → 1 ≤ Nat.log 2 x ∧ 2 ^ Nat.log 2 x ≤ x ∧ x < 2 ^ (Nat.log 2 x + 1))

/-- Dyadic-precision (`k = 2 ^ m`) integer core for Jacobsthal's function `Erdos687.Y`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ (2 ^ m) ≤ C ^ (2 ^ m) * x ^ (2 ^ m) * Nat.log 2 x ^ (2 * 2 ^ m + 1)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3.H2 := by
  rintro ⟨hlift, _⟩ h2 k hk
  obtain ⟨C, N, hbound⟩ := h2 k
  exact ⟨C, max N 2, hlift k (2 ^ k) C N Erdos687.Y hk Nat.lt_two_pow_self.le hbound⟩

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1
