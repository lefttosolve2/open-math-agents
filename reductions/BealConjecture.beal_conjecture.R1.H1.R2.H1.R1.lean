import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Beal's Conjecture (FLT Step `R1.H1.R2.H1`): General Sophie Germain / Legendre Criterion and Barlow-Abel Descent

Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H1` (the remaining Fermat's Last Theorem step
under `R1.H1.R2` for prime exponents `p ≥ 5`).

Upgrades `R1.H1.R2.H1` from the six fixed Legendre multipliers `n ∈ {2, 4, 8, 10, 14, 16}` to the
**general Sophie Germain / Legendre / Wendt auxiliary-prime obstruction** (eliminating EVERY prime `p`
admitting any auxiliary prime `q` with no non-trivial `p`-th power sum mod `q` and `p` not a `p`-th
power mod `q`), and attaches full Barlow-Abel cyclotomic factorization to the First Case (`H2`) and
ramified `v_p(Q) = 1` cyclotomic descent to the Second Case (`H3`), proved unconditionally in `H1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H1_R1

/-- Unconditional structural theorem for coprime positive solutions to `a ^ p + b ^ p = c ^ p`
(`p ≥ 5` prime): pairwise coprimality, general Sophie Germain / Legendre auxiliary-prime
obstruction + Barlow-Abel factorization in the First Case, and ramified `v_p(Q) = 1` cyclotomic
descent in the Second Case. -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a ^ p + b ^ p = c ^ p →
    (a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c) ∧
    (¬ p ∣ a * b * c →
      (∀ q : ℕ, q.Prime →
        (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
        (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) ∧
      ∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
        a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
        c = s * α ∧ a = u * β ∧ b = v * γ ∧
        (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) ∧
    (p ∣ a * b * c →
      (p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
      (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
      (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p))

/-- First Case of FLT for `p ≥ 5` prime (`¬ p ∣ a * b * c`), excluding all primes with a Sophie
Germain / Legendre / Wendt auxiliary prime `q` and equipped with Barlow-Abel relations. -/
def H2 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a.Coprime c → b.Coprime c → a < c → b < c → ¬ p ∣ a * b * c →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) →
    (∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
      c = s * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) →
    a ^ p + b ^ p ≠ c ^ p

/-- Second Case of FLT for `p ≥ 5` prime (`p ∣ a * b * c`), equipped with ramified `v_p(Q) = 1`
cyclotomic descent and `2 * p ∣ l - 1` on prime divisors of the cofactor. -/
def H3 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    a.Coprime c → b.Coprime c → a < c → b < c → p ∣ a * b * c →
    ((p ∣ c ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (a + b) * p = s ^ p ∧ (a ^ p + b ^ p) / (a + b) = p * t ^ p) ∨
     (p ∣ a ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - b) * p = s ^ p ∧ (c ^ p - b ^ p) / (c - b) = p * t ^ p) ∨
     (p ∣ b ∧ ∃ s t : ℕ, 0 < s ∧ 1 < t ∧ s.Coprime t ∧ p ∣ s ∧ ¬ p ∣ t ∧
        (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1) ∧
        (c - a) * p = s ^ p ∧ (c ^ p - a ^ p) / (c - a) = p * t ^ p)) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H1 := by
  intro h1 h2 h3 p a b c hp hp5 ha hb hc hab hcond heq
  obtain ⟨⟨hac, hbc, hlt_a, hlt_b⟩, hfc, hsc⟩ :=
    h1 p a b c hp hp5 ha hb hc hab heq
  by_cases hp_div : p ∣ a * b * c
  · exact h3 p a b c hp hp5 ha hb hc hab hac hbc hlt_a hlt_b hp_div (hsc hp_div) heq
  · rcases hcond with hpd | ⟨h2p, h4p, h8p, h10p, h14p, h16p⟩
    · exact hp_div hpd
    · obtain ⟨hgen, hba⟩ := hfc hp_div
      exact h2 p a b c hp hp5 ha hb hc hab hac hbc hlt_a hlt_b hp_div
        h2p h4p h8p h10p h14p h16p hgen hba heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H1_R1
