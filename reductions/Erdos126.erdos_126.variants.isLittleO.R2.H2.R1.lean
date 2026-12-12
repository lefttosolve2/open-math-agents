import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2
import Mathlib

/-!
# Exponential-to-Linear Binary-Log Reduction & Dyadic Precision (`Erdos126.isLittleO.R2.H2.R1`)

We deepen `OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H2` (the integer exponential core
`n ^ (m * f n) ≤ 2 ^ n` for Erdős Problem 126 on prime factors of pairwise sums) by eliminating
the exponential inequality completely in favor of a linear binary-logarithm bound at dyadic
precisions `m = 2 ^ j`:

1. **Exponential-to-Linear Binary-Log Bound & `m`-Monotonicity (`H1`)**:
   - **(Linear-to-Exponential Transfer)**: for all `n, m, k : ℕ`, if `2 ≤ n` and
     `m * k * (Nat.log 2 n + 1) ≤ n`, then `n ^ (m * k) ≤ 2 ^ n` (using `n < 2 ^ (Nat.log 2 n + 1)`);
   - **(Precision Monotonicity)**: for `m₁ ≤ m₂` and `1 ≤ n`, `n ^ (m₂ * k) ≤ 2 ^ n` implies
     `n ^ (m₁ * k) ≤ 2 ^ n`.
2. **Linear Binary-Log Dyadic Core (`H2`)**: reduces the conjecture strictly to proving
   `2 ^ j * f n * (Nat.log 2 n + 1) ≤ n` eventually for every dyadic precision `j : ℕ`.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1

/-- Linear binary-log sufficient condition for `n ^ (m * k) ≤ 2 ^ n` and `m₁ ≤ m₂` monotonicity. -/
def H1 : Prop :=
  (∀ n m k : ℕ, 2 ≤ n → m * k * (Nat.log 2 n + 1) ≤ n → n ^ (m * k) ≤ 2 ^ n) ∧
  (∀ n m₁ m₂ k : ℕ, 1 ≤ n → m₁ ≤ m₂ → n ^ (m₂ * k) ≤ 2 ^ n → n ^ (m₁ * k) ≤ 2 ^ n)

/-- Linear dyadic-precision core: eventually `2 ^ j * f n * (Nat.log 2 n + 1) ≤ n` for all `j`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Erdos126.IsMaximalAddFactorsCard f →
    ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ j * f n * (Nat.log 2 n + 1) ≤ n

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H2 := by
  rintro ⟨hlin, hmono⟩ h2 f hf m _hm
  obtain ⟨N, hN⟩ := h2 f hf m
  refine ⟨max N 2, fun n hn => ?_⟩
  have hN' : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hexp : n ^ (2 ^ m * f n) ≤ 2 ^ n := hlin n (2 ^ m) (f n) hn2 (hN n hN')
  exact hmono n m (2 ^ m) (f n) (by omega) Nat.lt_two_pow_self.le hexp

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1
