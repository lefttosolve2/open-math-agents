import OMAReductions.R_OeisA104320_conjecture_R1

-- Reduction OeisA104320.conjecture.R1.H2.R1 of step OeisA104320.conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Arithmetic Base-3 Digit Extraction for Sloane's Ternary-Zero Conjecture (`OeisA104320`)

Eliminates `List.count` and `Nat.digits 3` in `OMA.R_OeisA104320_conjecture_R1.H2` by showing that
any position `k ≥ 1` with `3 ^ k ≤ 2 ^ n` and `(2 ^ n / 3 ^ k) % 3 = 0` witnesses
`0 ∈ Nat.digits 3 (2 ^ n)` (position `k = 0` never yields `0` since `3 ∤ 2 ^ n`), hence
`0 < OeisA104320.a n`.
-/

namespace OMA.R_OeisA104320_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 2 * 3 ^ 45 < n → ∃ k : ℕ, 1 ≤ k ∧ 3 ^ k ≤ 2 ^ n ∧ (2 ^ n / 3 ^ k) % 3 = 0) →
  (∀ n : ℕ, 2 * 3 ^ 45 < n → 0 < OeisA104320.a n)

def H2 : Prop :=
  ∀ n : ℕ, 2 * 3 ^ 45 < n → ∃ k : ℕ, 1 ≤ k ∧ 3 ^ k ≤ 2 ^ n ∧ (2 ^ n / 3 ^ k) % 3 = 0

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA104320_conjecture_R1_H2_R1
