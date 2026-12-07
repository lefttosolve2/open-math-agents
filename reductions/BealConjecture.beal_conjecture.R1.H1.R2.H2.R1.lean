import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

/-!
# Signature (p, p, 3) over the integers (Darmon-Merel): p-th cyclotomic descent and obstructions

Reduction BealConjecture.beal_conjecture.R1.H1.R2.H2.R1 of step
BealConjecture.beal_conjecture.R1.H1.R2.H2.

For any primitive nonzero integer solution a ^ p + b ^ p = c ^ 3 with p >= 5 prime:
- H1 proves full p-th cyclotomic factorization over Z, splitting into the unramified
  branch (not p | a + b: a + b = s ^ 3, a ^ p + b ^ p = (a + b) * t ^ 3, 0 < t,
  (a + b) | t ^ 3 - p * a ^ (p - 1), every prime q | t satisfies 2 * p | q - 1, and
  2 | c -> 8 | a + b and t % 8 = (p : Z) % 8) and the ramified branch (p | a + b:
  (a + b) * p = s ^ 3, a ^ p + b ^ p = (a + b) * (p * t ^ 3), 0 < t, p | s, not p | t,
  (a + b) | t ^ 3 - a ^ (p - 1), p ^ 2 | t ^ 3 - a ^ (p - 1), every prime q | t satisfies
  2 * p | q - 1, and 2 | c -> 8 | a + b and t % 8 = 1).
- H2 isolates the unramified branch carrying all proven obstructions.
- H3 isolates the ramified branch carrying all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1

/-- Unconditional p-th cyclotomic descent, super-Taylor congruences, and 2-adic / mod-8
obstructions for primitive integer solutions to a ^ p + b ^ p = c ^ 3 with p >= 5 prime. -/
def H1 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → a ^ p + b ^ p = c ^ 3 →
    (¬ (p : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 0 < t ∧ IsCoprime s t ∧
      a + b = s ^ 3 ∧ a ^ p + b ^ p = (a + b) * t ^ 3 ∧
      (a + b) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) ∧
      ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = (p : ℤ) % 8)) ∨
    ((p : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 0 < t ∧ IsCoprime s t ∧
      (p : ℤ) ∣ s ∧ ¬ (p : ℤ) ∣ t ∧
      (a + b) * (p : ℤ) = s ^ 3 ∧ a ^ p + b ^ p = (a + b) * ((p : ℤ) * t ^ 3) ∧
      (a + b) ∣ t ^ 3 - a ^ (p - 1) ∧ (p : ℤ) ^ 2 ∣ t ^ 3 - a ^ (p - 1) ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) ∧
      ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = 1))

/-- Unramified (p, p, 3) over Z with p >= 5 prime and full p-th cyclotomic descent. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → ¬ (p : ℤ) ∣ a + b → s ≠ 0 → 0 < t → IsCoprime s t →
    a + b = s ^ 3 → a ^ p + b ^ p = (a + b) * t ^ 3 →
    (a + b) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) →
    ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = (p : ℤ) % 8) →
    a ^ p + b ^ p ≠ c ^ 3

/-- Ramified (p, p, 3) over Z with p >= 5 prime and full p-th cyclotomic descent. -/
def H3 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → (p : ℤ) ∣ a + b → s ≠ 0 → 0 < t → IsCoprime s t →
    (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t →
    (a + b) * (p : ℤ) = s ^ 3 → a ^ p + b ^ p = (a + b) * ((p : ℤ) * t ^ 3) →
    (a + b) ∣ t ^ 3 - a ^ (p - 1) → (p : ℤ) ^ 2 ∣ t ^ 3 - a ^ (p - 1) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) →
    ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = 1) →
    a ^ p + b ^ p ≠ c ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 h3 p a b c hp hp5 ha hb hc heq
  by_contra hnop
  have hab : IsCoprime a b := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨ha0, -⟩; exact ha ha0
    · intro l hl hla hlb
      have hq : l.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hl
      have hl_abs : (l.natAbs : ℤ) ∣ a ∧ (l.natAbs : ℤ) ∣ b :=
        ⟨Int.natAbs_dvd.mpr hla, Int.natAbs_dvd.mpr hlb⟩
      have hl_c3 : (l.natAbs : ℤ) ∣ c ^ 3 := by
        rw [← heq]
        exact dvd_add (dvd_pow hl_abs.1 (by omega)) (dvd_pow hl_abs.2 (by omega))
      have hl_c : (l.natAbs : ℤ) ∣ c :=
        (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hl_c3
      exact hnop ⟨l.natAbs, hq, hl_abs.1, hl_abs.2, hl_c⟩
  rcases h1 p a b c hp hp5 ha hb hc hab heq with
    ⟨hnp, s, t, hs0, ht0, hst, hs, ht, htay, hq, h2c⟩ |
    ⟨hpd, s, t, hs0, ht0, hst, hps, hpt, hs, ht, htay, hwief, hq, h2c⟩
  · exact h2 p a b c s t hp hp5 ha hb hc hab hnp hs0 ht0 hst hs ht htay hq h2c heq
  · exact h3 p a b c s t hp hp5 ha hb hc hab hpd hs0 ht0 hst hps hpt hs ht htay hwief hq h2c heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1
