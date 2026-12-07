import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1
import Mathlib

/-!
# Ramified quartic-output equation: mod-16, mod-5, quadratic-reciprocity, and mod-p obstructions

Reduction BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H2.R1 of step
BealConjecture.beal_conjecture.R1.H2.R2.H2.R1.H2.

For any primitive solution a ^ 4 + b ^ 4 = (p ^ 2 * s ^ 4 + t ^ 4) ^ p with p >= 5 prime,
p | a * b, not p | t, and c := p ^ 2 * s ^ 4 + t ^ 4:
- H1 proves unconditionally:
  * Parity & mod-16 obstruction: exactly one of a, b is even, c % 16 = 1, and either
    (2 | s and Odd t) or (Odd s and 2 | t and (p % 8 = 1 or p % 8 = 7)), closing all
    cases with Odd s, 2 | t, and p % 8 in {3, 5}, as well as Odd s and Odd t.
  * Every prime q | c satisfies q % 4 = 1 (since c = (p * s ^ 2) ^ 2 + (t ^ 2) ^ 2 with
    coprime summands).
  * Fermat Little Theorem mod p: either (p | a, not p | b, b ^ 4 % p = t ^ 4 % p) or
    (not p | a, p | b, a ^ 4 % p = t ^ 4 % p).
  * Mod-5 obstruction: not 5 | c.
- H2 isolates the even-s branch (2 | s and Odd t) carrying all proven obstructions.
- H3 isolates the even-t branch (Odd s, 2 | t, p % 8 = 1 or p % 8 = 7) carrying all obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1

/-- Unconditional mod-16, parity, quadratic-reciprocity, mod-p, and mod-5 obstructions for
a ^ 4 + b ^ 4 = (p ^ 2 * s ^ 4 + t ^ 4) ^ p. -/
def H1 : Prop :=
  ∀ {a b s t p : ℕ}, 1 < a → 1 < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 5 ≤ p → p ∣ a * b → ¬ p ∣ t →
    (p % 4 = 1 ∨ 5 ∣ a * b) → a ^ 4 + b ^ 4 = (p ^ 2 * s ^ 4 + t ^ 4) ^ p →
    let c := p ^ 2 * s ^ 4 + t ^ 4
    c % 16 = 1 ∧ ¬ 5 ∣ c ∧
    (∀ q : ℕ, q.Prime → q ∣ c → q % 4 = 1) ∧
    ((p ∣ a ∧ ¬ p ∣ b ∧ b ^ 4 % p = t ^ 4 % p) ∨
     (¬ p ∣ a ∧ p ∣ b ∧ a ^ 4 % p = t ^ 4 % p)) ∧
    ((2 ∣ s ∧ Odd t) ∨ (Odd s ∧ 2 ∣ t ∧ (p % 8 = 1 ∨ p % 8 = 7)))

/-- Even-s branch (2 | s and Odd t) with all proven obstructions. -/
def H2 : Prop :=
  ∀ {a b s t p : ℕ}, 1 < a → 1 < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 5 ≤ p → p ∣ a * b → ¬ p ∣ t →
    (p % 4 = 1 ∨ 5 ∣ a * b) → 2 ∣ s → Odd t →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → ¬ 5 ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 4 = 1) →
    ((p ∣ a ∧ ¬ p ∣ b ∧ b ^ 4 % p = t ^ 4 % p) ∨
     (¬ p ∣ a ∧ p ∣ b ∧ a ^ 4 % p = t ^ 4 % p)) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

/-- Even-t branch (Odd s, 2 | t, p % 8 in {1, 7}) with all proven obstructions. -/
def H3 : Prop :=
  ∀ {a b s t p : ℕ}, 1 < a → 1 < b → 0 < s → 0 < t → a.Coprime b →
    s.Coprime t → p.Prime → 5 ≤ p → p ∣ a * b → ¬ p ∣ t →
    (p % 4 = 1 ∨ 5 ∣ a * b) → Odd s → 2 ∣ t → (p % 8 = 1 ∨ p % 8 = 7) →
    (p ^ 2 * s ^ 4 + t ^ 4) % 16 = 1 → ¬ 5 ∣ p ^ 2 * s ^ 4 + t ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ p ^ 2 * s ^ 4 + t ^ 4 → q % 4 = 1) →
    ((p ∣ a ∧ ¬ p ∣ b ∧ b ^ 4 % p = t ^ 4 % p) ∨
     (¬ p ∣ a ∧ p ∣ b ∧ a ^ 4 % p = t ^ 4 % p)) →
    a ^ 4 + b ^ 4 ≠ (p ^ 2 * s ^ 4 + t ^ 4) ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 a b s t p ha hb hs ht hab hst hp hp5 hpab hpt hp5c heq
  obtain ⟨hc16, hc5, hq4, hmodp, hpar⟩ := h1 ha hb hs ht hab hst hp hp5 hpab hpt hp5c heq
  rcases hpar with ⟨h2s, hto⟩ | ⟨hso, h2t, hp8⟩
  · exact h2 ha hb hs ht hab hst hp hp5 hpab hpt hp5c h2s hto hc16 hc5 hq4 hmodp heq
  · exact h3 ha hb hs ht hab hst hp hp5 hpab hpt hp5c hso h2t hp8 hc16 hc5 hq4 hmodp heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H2_R1_H2_R1
