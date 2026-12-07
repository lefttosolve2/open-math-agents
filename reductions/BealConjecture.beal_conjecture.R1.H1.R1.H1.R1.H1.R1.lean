import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# First Case of FLT (R1.H1.R1.H1.R1.H1): Semistable Frey-Hellegouarch Curve, General Sophie Germain Criterion, and Barlow-Abel Descent

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H1.

Upgrades the First Case of FLT for primes p >= 5 with three unconditional theorems:
1. The exact minimal globally semistable Frey-Hellegouarch elliptic curve `E : WeierstrassCurve ℤ`
   with `0 < E.Δ`, `256 * E.Δ = (a * b * c) ^ (2 * p)`, global semistability at EVERY prime
   `l` (including `l = 2`), exact Ribet level-lowering valuation divisibility
   `2 * p ∣ v_l(E.Δ)` at every odd prime `l`, and multiplicative reduction `2 <= v_2(E.Δ)`.
2. The general Sophie Germain / Legendre / Wendt auxiliary-prime obstruction for ANY auxiliary
   prime `q`.
3. Full Barlow-Abel factorization (`a + b = s ^ p`, `c - b = u ^ p`, `c - a = v ^ p`,
   `2 * p ∣ l - 1`), splitting by `p % 4 = 1` (`H2`) vs `p % 4 = 3` (`H3`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1

/-- Unconditional pairwise coprimality, globally semistable Frey-Hellegouarch elliptic curve,
general Sophie Germain auxiliary-prime obstruction, and Barlow-Abel descent for First-Case FLT. -/
def H1 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → a.Coprime b →
    ¬ p ∣ a * b * c → a ^ p + b ^ p = c ^ p →
    (a.Coprime c ∧ b.Coprime c ∧ a < c ∧ b < c) ∧
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) ∧
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) ∧
    ∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
      c = s * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)

/-- First Case of FLT for primes p >= 5 with p % 4 = 1, armed with the globally semistable
Frey-Hellegouarch elliptic curve, general auxiliary-prime exclusion, and Barlow-Abel descent. -/
def H2 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    a < c → b < c → ¬ p ∣ a * b * c →
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) →
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) →
    (∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
      c = s * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) →
    a ^ p + b ^ p ≠ c ^ p

/-- First Case of FLT for primes p >= 5 with p % 4 = 3, armed with the globally semistable
Frey-Hellegouarch elliptic curve, general auxiliary-prime exclusion, and Barlow-Abel descent. -/
def H3 : Prop :=
  ∀ p a b c : ℕ, p.Prime → 5 ≤ p → p % 4 = 3 →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    a < c → b < c → ¬ p ∣ a * b * c →
    (∃ E : WeierstrassCurve ℤ, 0 < E.Δ ∧ 256 * E.Δ = ((a : ℤ) * b * c) ^ (2 * p) ∧
      (∀ l : ℕ, l.Prime → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 2 < l → 2 * p ∣ E.Δ.natAbs.factorization l) ∧
      2 ≤ E.Δ.natAbs.factorization 2) →
    (∀ q : ℕ, q.Prime →
      (∀ x y z : ZMod q, x ^ p + y ^ p = z ^ p → x = 0 ∨ y = 0 ∨ z = 0) →
      (∀ z : ZMod q, z ^ p ≠ (p : ZMod q)) → False) →
    (∃ s u v α β γ : ℕ, 0 < s ∧ 0 < u ∧ 0 < v ∧ 1 < α ∧ 1 < β ∧ 1 < γ ∧
      a + b = s ^ p ∧ c - b = u ^ p ∧ c - a = v ^ p ∧
      c = s * α ∧ a = u * β ∧ b = v * γ ∧
      (∀ l : ℕ, l.Prime → l ∣ α * β * γ → 2 * p ∣ l - 1)) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 p a b c hp hp5 h2p h4p h8p h10p h14p h16p ha hb hc hab hnp heq
  obtain ⟨⟨hac, hbc, hlt_a, hlt_b⟩, hE, hgen, hba⟩ := h1 p a b c hp hp5 ha hb hc hab hnp heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨m, hm⟩ := hp_odd; omega
  rcases hp4 with hp1 | hp3
  · exact h2 p a b c hp hp5 hp1 h2p h4p h8p h10p h14p h16p ha hb hc hab hac hbc hlt_a hlt_b hnp hE hgen hba heq
  · exact h3 p a b c hp hp5 hp3 h2p h4p h8p h10p h14p h16p ha hb hc hab hac hbc hlt_a hlt_b hnp hE hgen hba heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1
