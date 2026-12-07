import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Mixed Signature `a^5 + b^p != c^3` (`p > 109`): Semistable Frey-Hellegouarch Curve and 2-Adic/Mod-5 Split

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H1.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H1.

For any hypothetical primitive solution to `a ^ 5 + b ^ p = c ^ 3` (`p > 109` prime, `b % 2 = 1`,
`b.Coprime 15`, `¬ 3 ∣ c`, `29 ∣ a * c`, `11 ∣ c ∨ 19 ∣ a`), establishes unconditionally:
1. Full pairwise coprimality `a.Coprime c ∧ b.Coprime c`, exact parity & mod-8 obstructions:
   `(Even a ∧ Odd c ∧ b % 8 = c % 8) ∨ (Odd a ∧ Even c ∧ 8 ∣ a + b)`.
2. Explicit semistable Frey-Hellegouarch elliptic curve
   `E : Y² = X³ - 3 c² X + 2 (a⁵ - bᵖ)` over `WeierstrassCurve ℤ`, with exact invariants
   `E.c₄ = 144 * c ^ 2`, `E.Δ = 6912 * a ^ 5 * b ^ p ≠ 0`, full semistability at every prime
   `l >= 5`, Ribet valuation divisibility `p ∣ v_l(E.Δ)` at every prime `l ∣ b` (`l >= 5`), and
   `5 ∣ v_l(E.Δ)` at every prime `l ∣ a` (`l >= 5`).

Splits the residual cleanly into `5 ∣ a` (`H2`, carrying the mod-25 congruence classes) vs
`¬ 5 ∣ a` (`H3`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1

/-- Unconditional pairwise coprimality, mod-8 parity partition, and semistable Frey-Hellegouarch
elliptic curve for `a ^ 5 + b ^ p = c ^ 3` (`p > 109` prime). -/
def H1 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → p.Prime →
    109 < p → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ c → 29 ∣ a * c →
    (11 ∣ c ∨ 19 ∣ a) → a ^ 5 + b ^ p = c ^ 3 →
    (a.Coprime c ∧ b.Coprime c) ∧
    ((Even a ∧ Odd c ∧ b % 8 = c % 8) ∨ (Odd a ∧ Even c ∧ 8 ∣ a + b)) ∧
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (c : ℤ) ^ 2 ∧
      E.Δ = 6912 * (a : ℤ) ^ 5 * (b : ℤ) ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ b → p ∣ E.Δ.natAbs.factorization l) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ a → 5 ∣ E.Δ.natAbs.factorization l)

/-- Residual branch `5 ∣ a` armed with the semistable Frey-Hellegouarch curve, parity/mod-8, and
mod-25 congruence classes. -/
def H2 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 109 < p → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ c → 29 ∣ a * c →
    (11 ∣ c ∨ 19 ∣ a) → 5 ∣ a → (p % 4 = 3 → c % 25 ∈ [1, 4, 11, 14, 21, 24]) →
    ((Even a ∧ Odd c ∧ b % 8 = c % 8) ∨ (Odd a ∧ Even c ∧ 8 ∣ a + b)) →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (c : ℤ) ^ 2 ∧
      E.Δ = 6912 * (a : ℤ) ^ 5 * (b : ℤ) ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ b → p ∣ E.Δ.natAbs.factorization l) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ a → 5 ∣ E.Δ.natAbs.factorization l)) →
    a ^ 5 + b ^ p ≠ c ^ 3

/-- Residual branch `¬ 5 ∣ a` armed with the semistable Frey-Hellegouarch curve and parity/mod-8. -/
def H3 : Prop :=
  ∀ {a b c p : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → 109 < p → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ c → 29 ∣ a * c →
    (11 ∣ c ∨ 19 ∣ a) → ¬ 5 ∣ a →
    ((Even a ∧ Odd c ∧ b % 8 = c % 8) ∨ (Odd a ∧ Even c ∧ 8 ∣ a + b)) →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (c : ℤ) ^ 2 ∧
      E.Δ = 6912 * (a : ℤ) ^ 5 * (b : ℤ) ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ b → p ∣ E.Δ.natAbs.factorization l) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → l ∣ a → 5 ∣ E.Δ.natAbs.factorization l)) →
    a ^ 5 + b ^ p ≠ c ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 a b c p ha hb hc hab hp hp109 hb2 hb15 h3c h29 h1119 h25 heq
  obtain ⟨⟨hac, hbc⟩, hpar, hE⟩ := h1 ha hb hc hab hp hp109 hb2 hb15 h3c h29 h1119 heq
  by_cases h5a : 5 ∣ a
  · exact h2 ha hb hc hab hac hbc hp hp109 hb2 hb15 h3c h29 h1119 h5a (fun hp3 => h25 ⟨h5a, hp3⟩) hpar hE heq
  · exact h3 ha hb hc hab hac hbc hp hp109 hb2 hb15 h3c h29 h1119 h5a hpar hE heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H1_R1
