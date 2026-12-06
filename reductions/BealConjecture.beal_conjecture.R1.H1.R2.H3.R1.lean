import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib

/-!
# Signature (3, 3, p) over the integers: cubic cyclotomic descent and 2-adic/mod-8 obstructions

Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1 of step
BealConjecture.beal_conjecture.R1.H1.R2.H3.

For any primitive nonzero integer solution a ^ 3 + b ^ 3 = c ^ p with p >= 5 prime:
- H1 proves full cubic cyclotomic factorization over Z, splitting into the unramified
  branch (not 3 | a + b: a + b = s ^ p, a ^ 2 - a * b + b ^ 2 = t ^ p, 1 < t, all
  prime divisors q | t satisfy q % 6 = 1, and if 2 | c then 2 ^ p | a + b and t % 8 = 3)
  and the ramified branch (3 | a + b: (a + b) * 3 = s ^ p, a ^ 2 - a * b + b ^ 2 = 3 * t ^ p,
  1 < t, not 3 | t, all prime divisors q | t satisfy q % 6 = 1, and if 2 | c then
  2 ^ p | a + b and t % 8 = 1), closing the trivial cofactor cases t = 1 unconditionally.
- H2 isolates the unramified branch carrying all proven obstructions.
- H3 isolates the ramified branch carrying all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1

/-- Unconditional cubic cyclotomic descent and mod-8 / 2-adic obstructions for primitive
integer solutions to a ^ 3 + b ^ 3 = c ^ p with p >= 5 prime. -/
def H1 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → a ^ 3 + b ^ 3 = c ^ p →
    (¬ (3 : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 1 < t ∧ IsCoprime s t ∧
      a + b = s ^ p ∧ a ^ 2 - a * b + b ^ 2 = t ^ p ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q % 6 = 1) ∧
      ((2 : ℤ) ∣ c → (2 : ℤ) ^ p ∣ a + b ∧ t % 8 = 3)) ∨
    ((3 : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 1 < t ∧ IsCoprime s t ∧
      (3 : ℤ) ∣ s ∧ ¬ (3 : ℤ) ∣ t ∧
      (a + b) * 3 = s ^ p ∧ a ^ 2 - a * b + b ^ 2 = 3 * t ^ p ∧
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q % 6 = 1) ∧
      ((2 : ℤ) ∣ c → (2 : ℤ) ^ p ∣ a + b ∧ t % 8 = 1))

/-- Unramified (3, 3, p) over Z with p >= 5 prime and full cubic cyclotomic descent. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → ¬ (3 : ℤ) ∣ a + b → s ≠ 0 → 1 < t → IsCoprime s t →
    a + b = s ^ p → a ^ 2 - a * b + b ^ 2 = t ^ p →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q % 6 = 1) →
    ((2 : ℤ) ∣ c → (2 : ℤ) ^ p ∣ a + b ∧ t % 8 = 3) →
    a ^ 3 + b ^ 3 ≠ c ^ p

/-- Ramified (3, 3, p) over Z with p >= 5 prime and full cubic cyclotomic descent. -/
def H3 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → (3 : ℤ) ∣ a + b → s ≠ 0 → 1 < t → IsCoprime s t →
    (3 : ℤ) ∣ s → ¬ (3 : ℤ) ∣ t →
    (a + b) * 3 = s ^ p → a ^ 2 - a * b + b ^ 2 = 3 * t ^ p →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q % 6 = 1) →
    ((2 : ℤ) ∣ c → (2 : ℤ) ^ p ∣ a + b ∧ t % 8 = 1) →
    a ^ 3 + b ^ 3 ≠ c ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H3 := by
  intro h1 h2 h3 p a b c hp hp5 ha hb hc heq
  by_contra hnop
  have hab : IsCoprime a b := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨ha0, -⟩; exact ha ha0
    · intro l hl hla hlb
      have hq : l.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hl
      have hl_abs : (l.natAbs : ℤ) ∣ a ∧ (l.natAbs : ℤ) ∣ b :=
        ⟨Int.natAbs_dvd.mpr hla, Int.natAbs_dvd.mpr hlb⟩
      have hl_cp : (l.natAbs : ℤ) ∣ c ^ p := by
        rw [← heq]
        exact dvd_add (dvd_pow hl_abs.1 (by omega)) (dvd_pow hl_abs.2 (by omega))
      have hl_c : (l.natAbs : ℤ) ∣ c :=
        (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hl_cp
      exact hnop ⟨l.natAbs, hq, hl_abs.1, hl_abs.2, hl_c⟩
  rcases h1 p a b c hp hp5 ha hb hc hab heq with
    ⟨h3d, s, t, hs0, ht1, hst, hs, ht, hq, h2c⟩ |
    ⟨h3d, s, t, hs0, ht1, hst, h3s, h3t, hs, ht, hq, h2c⟩
  · exact h2 p a b c s t hp hp5 ha hb hc hab h3d hs0 ht1 hst hs ht hq h2c heq
  · exact h3 p a b c s t hp hp5 ha hb hc hab h3d hs0 ht1 hst h3s h3t hs ht hq h2c heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1
