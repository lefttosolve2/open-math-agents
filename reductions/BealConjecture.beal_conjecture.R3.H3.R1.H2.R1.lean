import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1
import Mathlib

/-!
# Degree-seven unramified cyclotomic step: congruence obstructions, r=4 parity closure, and exponent split

Reduction BealConjecture.beal_conjecture.R3.H3.R1.H2.R1 of step
BealConjecture.beal_conjecture.R3.H3.R1.H2.

For the degree-seven unramified cyclotomic equation (a ^ 7 + b ^ 7) / (a + b) = t ^ r
with a + b = s ^ r, t = s ^ 6 - 7 * j, and every prime l | t satisfying 14 | l - 1:
- H1 proves unconditionally:
  * 2 <= s, 15 <= t, t % 14 = 1, t ^ r % 14 = 1, Odd t, s.Coprime t, not 7 | s.
  * Degree-7 Taylor congruence: (s ^ r : Z) | t ^ r - 7 * a ^ 6.
  * When r = 4: Odd s (closing the entire even-s branch for r = 4 via mod-8 obstruction
    t ^ 4 = 1 != 7 = 7 * a ^ 6 (mod 8)).
  * When Odd r and 2 | s: 2 ^ r | a + b and t % 8 = 7.
- H2 isolates the small-exponent window r in {3, 4, 5, 7} carrying all proven obstructions.
- H3 isolates prime exponents r >= 11 carrying both the three distinct prime witnesses
  from R3.H3.R1 and all proven congruence obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1

/-- Unconditional arithmetic, Taylor congruence, r = 4 odd-s closure, and 2-adic / mod-8
obstructions for the degree-seven unramified cyclotomic step. -/
def H1 : Prop :=
  ∀ a b r s j : ℕ, 0 < a → 0 < b → a.Coprime b →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ 7 ∣ a + b → a + b = s ^ r → 0 < j →
    let t := s ^ 6 - 7 * j
    1 < t → (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    (a ^ 7 + b ^ 7) / (a + b) = t ^ r →
    2 ≤ s ∧ 15 ≤ t ∧ t % 14 = 1 ∧ t ^ r % 14 = 1 ∧ Odd t ∧ s.Coprime t ∧ ¬ 7 ∣ s ∧
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - 7 * (a : ℤ) ^ 6 ∧
    (r = 4 → Odd s) ∧
    (Odd r → 2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = 7)

/-- Small-exponent window r in {3, 4, 5, 7} for the degree-seven unramified cyclotomic step. -/
def H2 : Prop :=
  ∀ a b r s j : ℕ, 0 < a → 0 < b → a.Coprime b →
    (r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 7) → ¬ 7 ∣ a + b → a + b = s ^ r → 0 < j →
    let t := s ^ 6 - 7 * j
    2 ≤ s → 15 ≤ t → t % 14 = 1 → t ^ r % 14 = 1 → Odd t → s.Coprime t → ¬ 7 ∣ s →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    r * (7 * j) ≤ 63 * t →
    (7 ≤ r → (7 * j) * s ^ (r - 7 + 1) < min a b) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - 7 * (a : ℤ) ^ 6 →
    (r = 4 → Odd s) →
    (Odd r → 2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = 7) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

/-- Prime output exponents r >= 11 for the degree-seven unramified cyclotomic step, carrying
both the three distinct prime witnesses and all proven congruence obstructions. -/
def H3 : Prop :=
  ∀ a b r s j : ℕ, 0 < a → 0 < b → a.Coprime b →
    r.Prime → 11 ≤ r → ¬ 7 ∣ a + b → a + b = s ^ r → 0 < j →
    let t := s ^ 6 - 7 * j
    2 ≤ s → 15 ≤ t → t % 14 = 1 → t ^ r % 14 = 1 → Odd t → s.Coprime t → ¬ 7 ∣ s →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    r * (7 * j) ≤ 63 * t →
    (7 * j) * s ^ (r - 7 + 1) < min a b →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - 7 * (a : ℤ) ^ 6 →
    (2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = 7) →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧ r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.H2 := by
  intro h1 h2 h3 a b r s j ha hb hab hr h7 hs hj t ht1 hl14 hgap hmin hwit heq
  obtain ⟨hs2, ht15, ht14, htr14, htodd, hst, hn7s, htay, hr4s, h2s⟩ :=
    h1 a b r s j ha hb hab hr h7 hs hj ht1 hl14 heq
  rcases hr with rfl | ⟨hrp, hrodd⟩
  · exact h2 a b 4 s j ha hb hab (Or.inr (Or.inl rfl)) h7 hs hj hs2 ht15 ht14 htr14 htodd hst hn7s
      hl14 hgap hmin htay hr4s h2s heq
  · by_cases h11 : 11 ≤ r
    · exact h3 a b r s j ha hb hab hrp h11 h7 hs hj hs2 ht15 ht14 htr14 htodd hst hn7s
        hl14 hgap (hmin (by omega)) htay (h2s hrodd) (hwit h11) heq
    · have hsmall : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 7 := by
        obtain ⟨m, hm⟩ := hrodd
        have hr2 := hrp.two_le
        have hne9 : r ≠ 9 := by intro h9; rw [h9] at hrp; exact absurd hrp (by decide)
        omega
      exact h2 a b r s j ha hb hab hsmall h7 hs hj hs2 ht15 ht14 htr14 htodd hst hn7s
        hl14 hgap hmin htay hr4s h2s heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R1
