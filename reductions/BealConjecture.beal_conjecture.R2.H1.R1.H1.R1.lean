import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib

/-!
# Composite-base Beal equation: pairwise coprimality, parity/mod-16/QR obstructions, and z-parity split

Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R1 of step
BealConjecture.beal_conjecture.R2.H1.R1.H1.

For any primitive Beal equation a ^ x + b ^ y = c ^ z (2 < x, y, z, neither a nor b a
power of 2) where c has two distinct prime divisors p != q:
- H1 proves unconditionally:
  * Pairwise coprimality: a.Coprime c and b.Coprime c.
  * Exact parity partition with 2-adic valuation and mod-8 congruence.
  * When Even z (so 4 <= z): either (2 | a, Odd b, Odd c, b ^ y % 8 = 1), or
    (Odd a, 2 | b, Odd c, a ^ x % 8 = 1), or (Odd a, Odd b, 2 | c, Odd x or Odd y,
    and (a ^ x + b ^ y) % 16 = 0).
  * When Even x and Even y: Odd c and every prime l | c satisfies l % 4 = 1.
- H2 isolates Even z (4 <= z even) carrying all proven obstructions.
- H3 isolates Odd z (3 <= z odd) carrying all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1

/-- Unconditional pairwise coprimality, parity/mod-8/mod-16, and quadratic-reciprocity
obstructions for composite-base Beal equations a ^ x + b ^ y = c ^ z. -/
def H1 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    Nat.Coprime a b → a ^ x + b ^ y = c ^ z →
    a.Coprime c ∧ b.Coprime c ∧
    ((2 ∣ a ∧ Odd b ∧ Odd c ∧ 2 ^ x ∣ a ^ x ∧ b ^ y % 8 = c ^ z % 8) ∨
     (Odd a ∧ 2 ∣ b ∧ Odd c ∧ 2 ^ y ∣ b ^ y ∧ a ^ x % 8 = c ^ z % 8) ∨
     (Odd a ∧ Odd b ∧ 2 ∣ c ∧ 2 ^ z ∣ c ^ z ∧ (a ^ x + b ^ y) % 8 = 0)) ∧
    (Even z →
      (2 ∣ a ∧ Odd b ∧ Odd c ∧ b ^ y % 8 = 1) ∨
      (Odd a ∧ 2 ∣ b ∧ Odd c ∧ a ^ x % 8 = 1) ∨
      (Odd a ∧ Odd b ∧ 2 ∣ c ∧ (Odd x ∨ Odd y) ∧ (a ^ x + b ^ y) % 16 = 0)) ∧
    (Even x → Even y → Odd c ∧ (∀ l : ℕ, l.Prime → l ∣ c → l % 4 = 1))

/-- Even-z branch (4 <= z even) with proven coprimality, mod-8/16, and QR obstructions. -/
def H2 : Prop :=
  ∀ {a b c x y z p q : ℕ}, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    Even z → Nat.Coprime a b → a.Coprime c → b.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    ((2 ∣ a ∧ Odd b ∧ Odd c ∧ b ^ y % 8 = 1) ∨
     (Odd a ∧ 2 ∣ b ∧ Odd c ∧ a ^ x % 8 = 1) ∨
     (Odd a ∧ Odd b ∧ 2 ∣ c ∧ (Odd x ∨ Odd y) ∧ (a ^ x + b ^ y) % 16 = 0)) →
    (Even x → Even y → Odd c ∧ (∀ l : ℕ, l.Prime → l ∣ c → l % 4 = 1)) →
    a ^ x + b ^ y ≠ c ^ z

/-- Odd-z branch (3 <= z odd) with proven coprimality, parity/mod-8, and QR obstructions. -/
def H3 : Prop :=
  ∀ {a b c x y z p q : ℕ}, 0 < a → 0 < b → 0 < c → 2 < x → 2 < y → 2 < z →
    Odd z → Nat.Coprime a b → a.Coprime c → b.Coprime c →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    ((2 ∣ a ∧ Odd b ∧ Odd c ∧ 2 ^ x ∣ a ^ x ∧ b ^ y % 8 = c ^ z % 8) ∨
     (Odd a ∧ 2 ∣ b ∧ Odd c ∧ 2 ^ y ∣ b ^ y ∧ a ^ x % 8 = c ^ z % 8) ∨
     (Odd a ∧ Odd b ∧ 2 ∣ c ∧ 2 ^ z ∣ c ^ z ∧ (a ^ x + b ^ y) % 8 = 0)) →
    (Even x → Even y → Odd c ∧ (∀ l : ℕ, l.Prime → l ∣ c → l % 4 = 1)) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 h3 a b c x y z p q ha hb hc hx hy hz hab ha2 hb2 hp hq hpq hpc hqc heq
  obtain ⟨hAC, hBC, hpar8, hevenz, hevenxy⟩ := h1 ha hb hc hx hy hz hab heq
  rcases Nat.even_or_odd z with hze | hzo
  · exact h2 ha hb hc hx hy hz hze hab hAC hBC ha2 hb2 hp hq hpq hpc hqc (hevenz hze) hevenxy heq
  · exact h3 ha hb hc hx hy hz hzo hab hAC hBC ha2 hb2 hp hq hpq hpc hqc hpar8 hevenxy heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
