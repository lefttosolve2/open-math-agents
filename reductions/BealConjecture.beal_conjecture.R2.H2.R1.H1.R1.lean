import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib.Tactic

/-!
# Power-of-Two Gaps `2^k + b^p != c^r` (R2.H2.R1.H1): 2-Adic Obstructions and Three-Family Partition

Reduction BealConjecture.beal_conjecture.R2.H2.R1.H1.R1 of step
BealConjecture.beal_conjecture.R2.H2.R1.H1.

For odd coprime `b, c`, coprime exponents `p, r ∈ {4} ∪ {odd primes}`, and `2 < k` with
`2 ^ k + b ^ p = c ^ r`:
* `H1` proves unconditionally the sharp 2-adic mod-8/mod-16 obstructions:
  - `p = 4 → r.Prime ∧ 2 < r ∧ c % 8 = 1 ∧ (4 ≤ k → c ^ r % 16 = 1)`
  - `r = 4 → p.Prime ∧ 2 < p ∧ k % 2 = 1 ∧ b % 8 = 1 ∧ (4 ≤ k → b ^ p % 16 = 1)`
  - `Odd p → Odd r → b % 8 = c % 8`.
* `H2` isolates the quartic-left branch `p = 4` (`2 ^ k + b ^ 4 ≠ c ^ r`, `r > 30` prime,
  `r % 8 = 7`, `6 ∣ k`, `3 ∣ b`, `c % 8 = 1`, carrying the Lucas witness).
* `H3` isolates the quartic-right branch `r = 4` (`2 ^ k + b ^ p ≠ c ^ 4`, `p` odd prime,
  `k % 2 = 1`, `¬ IsSquare b`, `b % 8 = 1`).
* `H4` isolates the distinct odd-prime branch `p != r` odd primes (`b % 8 = c % 8`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1

/-- Unconditional 2-adic mod-8 and mod-16 obstructions for `2 ^ k + b ^ p = c ^ r`. -/
def H1 : Prop :=
  ∀ {b c p r k : ℕ}, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Coprime r →
    (p = 4 ∨ (p.Prime ∧ 2 < p)) → (r = 4 ∨ (r.Prime ∧ 2 < r)) → 2 < k →
    (k % 2 = 1 ∨ r % 2 = 1) → 2 ^ k + b ^ p = c ^ r →
    (p = 4 → r.Prime ∧ 2 < r ∧ c % 8 = 1 ∧ (4 ≤ k → c ^ r % 16 = 1)) ∧
    (r = 4 → p.Prime ∧ 2 < p ∧ k % 2 = 1 ∧ b % 8 = 1 ∧ (4 ≤ k → b ^ p % 16 = 1)) ∧
    (Odd p → Odd r → b % 8 = c % 8)

/-- Quartic-left branch `2^k + b^4 != c^r` (`r > 30` prime, `r % 8 = 7`, `6 | k`, `3 | b`, `c % 8 = 1`). -/
def H2 : Prop :=
  ∀ {b c r k : ℕ}, b % 2 = 1 → c % 2 = 1 → b.Coprime c → r.Prime → 30 < r →
    r % 8 = 7 → 2 < k → 6 ∣ k → 3 ∣ b → c % 8 = 1 → (4 ≤ k → c ^ r % 16 = 1) →
    (∃ P : ℤ, ∃ U : ℕ → ℤ, 1 < (c : ℤ) ∧ IsCoprime P (c : ℤ) ∧
      (¬ (c : ℤ) ∣ P ^ 2) ∧ P ^ 2 < 4 * (c : ℤ) ∧ U 0 = 0 ∧ U 1 = 1 ∧
      (∀ j, U (j + 2) = P * U (j + 1) - (c : ℤ) * U j) ∧ U r = -1) →
    (∀ u d : ℕ, b ^ 4 = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ 4 ≠ c ^ r

/-- Quartic-right branch `2^k + b^p != c^4` (`p` odd prime, `k` odd, `b % 8 = 1`, `¬ IsSquare b`). -/
def H3 : Prop :=
  ∀ {b c p k : ℕ}, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Prime → 2 < p →
    2 < k → k % 2 = 1 → ¬ IsSquare b → b % 8 = 1 → (4 ≤ k → b ^ p % 16 = 1) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ 4 ≠ u ^ 2) →
    2 ^ k + b ^ p ≠ c ^ 4

/-- Distinct odd-prime branch `2^k + b^p != c^r` (`p != r` odd primes, `b % 8 = c % 8`). -/
def H4 : Prop :=
  ∀ {b c p r k : ℕ}, b % 2 = 1 → c % 2 = 1 → b.Coprime c → p.Prime → r.Prime →
    2 < p → 2 < r → p ≠ r → 2 < k → b % 8 = c % 8 →
    (¬ IsSquare b ∨ (6 ∣ k ∧ 30 < r ∧ r % 8 = 7 ∧ 3 ∣ b)) →
    (p ≠ 3 ∨ r ≠ 23) → (p ≠ 23 ∨ r ≠ 3) →
    (∀ d u : ℕ, b ^ p = d ^ 3 → c ^ r ≠ u ^ 2) →
    (∀ u d : ℕ, b ^ p = u ^ 2 → c ^ r ≠ d ^ 3) →
    2 ^ k + b ^ p ≠ c ^ r

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 b c p r k hb hc hbc hpr hp hr hk hkr hsq h32 h23 h323 h233 heq
  obtain ⟨hp4, hr4, hodd⟩ := h1 hb hc hbc hpr hp hr hk hkr heq
  rcases hp with rfl | ⟨hpp, hp2⟩
  · obtain ⟨hrp, _, hc8, hc16⟩ := hp4 rfl
    have hnot_odd : ¬ Odd (4 : ℕ) := by decide
    rcases hsq with ⟨ho, _⟩ | ⟨hk6, _, hr30, hr8, h3b, hluc⟩
    · exact (hnot_odd ho).elim
    · exact h2 hb hc hbc hrp hr30 hr8 hk hk6 h3b hc8 hc16 hluc h23 heq
  · rcases hr with rfl | ⟨hrp, hr2⟩
    · obtain ⟨_, _, hk2, hb8, hb16⟩ := hr4 rfl
      have hnsq : ¬ IsSquare b := by
        rcases hsq with ⟨_, hns⟩ | ⟨_, h4p, _, _, _, _⟩
        · exact hns
        · exact ((by decide : ¬ Nat.Prime 4) h4p).elim
      exact h3 hb hc hbc hpp hp2 hk hk2 hnsq hb8 hb16 h32 heq
    · have hp_odd : Odd p := hpp.odd_of_ne_two (by omega)
      have hr_odd : Odd r := hrp.odd_of_ne_two (by omega)
      have hpne : p ≠ r := by
        intro h; subst h
        have h1 : Nat.gcd p p = 1 := hpr
        rw [Nat.gcd_self] at h1
        exact hpp.ne_one h1
      have hsq' : ¬ IsSquare b ∨ (6 ∣ k ∧ 30 < r ∧ r % 8 = 7 ∧ 3 ∣ b) := by
        rcases hsq with ⟨_, hns⟩ | ⟨hk6, _, hr30, hr8, h3b, _⟩
        · exact Or.inl hns
        · exact Or.inr ⟨hk6, hr30, hr8, h3b⟩
      exact h4 hb hc hbc hpp hrp hp2 hr2 hpne hk (hodd hp_odd hr_odd) hsq' h323 h233 h32 h23 heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H1_R1
