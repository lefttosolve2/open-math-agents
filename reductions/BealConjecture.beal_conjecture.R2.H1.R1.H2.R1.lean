import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

/-!
# Odd prime-power Beal equation with gcd(x, y) = 2 ^ t: exponent-gcd split and quartic closures

Reduction BealConjecture.beal_conjecture.R2.H1.R1.H2.R1 of step
BealConjecture.beal_conjecture.R2.H1.R1.H2.

Separates a ^ x + b ^ y = p ^ k (p odd prime, 2 < x, y, k, gcd(x, y) = 2 ^ t) by t:
- H1 establishes unconditionally:
  * Parity & mod-8 obstruction for all t: exactly one of a, b is even, and the odd summand
    satisfies b ^ y % 8 = p ^ k % 8 (if 2 | a) or a ^ x % 8 = p ^ k % 8 (if 2 | b).
  * For t = 1 (gcd(x, y) = 2, so 4 <= x, y are both even): p % 4 = 1, p ^ k % 8 = 1, and
    p % 8 = 1 or (p % 8 = 5 and Even k), closing all primes p = 3 (mod 4).
  * For t >= 2 (4 | x and 4 | y, giving A ^ 4 + B ^ 4 = p ^ k): Odd k (closing all even k
    via Fermat's right-triangle theorem), not 3 | k (closing all 3 | k via our complete
    elementary proof of A ^ 4 + B ^ 4 != C ^ 3 in Z[i]), 5 <= k, and p % 16 = 1 (17 <= p).
- H2 isolates t = 0 (Nat.Coprime x y) with parity and mod-8 obstructions.
- H3 isolates t = 1 (Nat.gcd x y = 2) with p % 4 = 1 and mod-8/even-k obstructions.
- H4 isolates 2 <= t (4 | x and 4 | y) with Odd k, not 3 | k, 5 <= k, and p % 16 = 1.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1

/-- Unconditional parity, mod-8, quadratic-reciprocity (p % 4 = 1), Fermat (4,4,2),
and elementary Gaussian-integer (4,4,3) obstructions for a ^ x + b ^ y = p ^ k
with gcd(x, y) = 2 ^ t. -/
def H1 : Prop :=
  ∀ {a b x y p k t : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → 2 < p → p.Prime → Nat.gcd x y = 2 ^ t →
    a ^ x + b ^ y = p ^ k →
    ((2 ∣ a ∧ Odd b ∧ b ^ y % 8 = p ^ k % 8) ∨ (Odd a ∧ 2 ∣ b ∧ a ^ x % 8 = p ^ k % 8)) ∧
    (t = 1 → 2 ∣ x ∧ 2 ∣ y ∧ p % 4 = 1 ∧ p ^ k % 8 = 1 ∧ (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even k))) ∧
    (2 ≤ t → 4 ∣ x ∧ 4 ∣ y ∧ Odd k ∧ ¬ 3 ∣ k ∧ 5 ≤ k ∧ p % 16 = 1)

/-- Coprime-exponent case (t = 0, Nat.Coprime x y) with parity and mod-8 obstructions. -/
def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime → Nat.Coprime x y →
    ((2 ∣ a ∧ Odd b ∧ b ^ y % 8 = p ^ k % 8) ∨ (Odd a ∧ 2 ∣ b ∧ a ^ x % 8 = p ^ k % 8)) →
    a ^ x + b ^ y ≠ p ^ k

/-- Even-exponent gcd-two case (t = 1, Nat.gcd x y = 2) with p % 4 = 1 and mod-8 obstructions. -/
def H3 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime →
    Nat.gcd x y = 2 → 2 ∣ x → 2 ∣ y → p % 4 = 1 → p ^ k % 8 = 1 →
    (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even k)) →
    a ^ x + b ^ y ≠ p ^ k

/-- Quartic-exponent case (2 <= t, 4 | x and 4 | y) with Odd k, not 3 | k, 5 <= k, p % 16 = 1. -/
def H4 : Prop :=
  ∀ {a b x y p k t : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) →
    (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) → 2 < p → p.Prime →
    2 ≤ t → Nat.gcd x y = 2 ^ t → 4 ∣ x → 4 ∣ y →
    Odd k → ¬ 3 ∣ k → 5 ≤ k → p % 16 = 1 →
    a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 a b x y p k t ha hb hx hy hk hab ha2 hb2 hp2 hp hgcd heq
  obtain ⟨hpar, ht1, ht2⟩ := h1 ha hb hx hy hk hab hp2 hp hgcd heq
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | hgt1
  · have ht0' : t = 0 := by omega
    subst ht0'
    have hcop_xy : Nat.Coprime x y := by simpa [Nat.Coprime] using hgcd
    exact h2 ha hb hx hy hk hab ha2 hb2 hp2 hp hcop_xy hpar heq
  · obtain ⟨h2x, h2y, hp4, hpk8, hp8⟩ := ht1 rfl
    have hgcd2 : Nat.gcd x y = 2 := by simpa using hgcd
    exact h3 ha hb hx hy hk hab ha2 hb2 hp2 hp hgcd2 h2x h2y hp4 hpk8 hp8 heq
  · have hge2 : 2 ≤ t := by omega
    obtain ⟨h4x, h4y, hkodd, hk3, hk5, hp16⟩ := ht2 hge2
    exact h4 ha hb hx hy hk hab ha2 hb2 hp2 hp hge2 hgcd h4x h4y hkodd hk3 hk5 hp16 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
