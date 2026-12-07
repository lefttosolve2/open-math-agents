import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Signature (p, p, 3) over Z (Darmon-Merel): Semistable Frey-Hellegouarch Curve and p-th Cyclotomic Descent

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H3.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H3.

For any primitive nonzero integer solution `a ^ p + b ^ p = c ^ 3` with `p >= 5` prime:
- `H1` constructs Darmon-Merel's Frey-Hellegouarch elliptic curve `E : WeierstrassCurve ℤ`
  (`Y² = X³ - 3 c² X + 2 (a^p - b^p)`) with `E.Δ = 6912 * a^p * b^p ≠ 0`, `E.c₄ = 144 * c^2`,
  semistable at every prime `l >= 5`, with Ribet valuation divisibility `p ∣ v_l(E.Δ)`, AND
  proves full `p`-th cyclotomic descent with super-Taylor congruences and 2-adic / mod-8
  obstructions in both unramified (`¬ p ∣ a + b`) and ramified (`p ∣ a + b`) branches.
- `H2` isolates the unramified branch armed with `E` and all proven obstructions.
- `H3` isolates the ramified branch armed with `E` and all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1

/-- Unconditional Darmon-Merel Frey-Hellegouarch elliptic curve, semistability, Ribet valuation
divisibility, p-th cyclotomic descent, super-Taylor congruences, and mod-8 obstructions. -/
def H1 : Prop :=
  ∀ (p : ℕ) (a b c : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → a ^ p + b ^ p = c ^ 3 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * c ^ 2 ∧ E.Δ = 6912 * a ^ p * b ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → p ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ (p : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 0 < t ∧ IsCoprime s t ∧
        a + b = s ^ 3 ∧ a ^ p + b ^ p = (a + b) * t ^ 3 ∧
        (a + b) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) ∧
        (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) ∧
        ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = (p : ℤ) % 8)) ∨
     ((p : ℤ) ∣ a + b ∧ ∃ s t : ℤ, s ≠ 0 ∧ 0 < t ∧ IsCoprime s t ∧
        (p : ℤ) ∣ s ∧ ¬ (p : ℤ) ∣ t ∧
        (a + b) * (p : ℤ) = s ^ 3 ∧ a ^ p + b ^ p = (a + b) * ((p : ℤ) * t ^ 3) ∧
        (a + b) ∣ t ^ 3 - a ^ (p - 1) ∧ (p : ℤ) ^ 2 ∣ t ^ 3 - a ^ (p - 1) ∧
        (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) ∧
        ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = 1)))

/-- Unramified (p, p, 3) over Z with p >= 5 prime, armed with the semistable Frey-Hellegouarch
elliptic curve and full p-th cyclotomic descent. -/
def H2 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → ¬ (p : ℤ) ∣ a + b → s ≠ 0 → 0 < t → IsCoprime s t →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * c ^ 2 ∧ E.Δ = 6912 * a ^ p * b ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → p ∣ E.Δ.natAbs.factorization l)) →
    a + b = s ^ 3 → a ^ p + b ^ p = (a + b) * t ^ 3 →
    (a + b) ∣ t ^ 3 - (p : ℤ) * a ^ (p - 1) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) →
    ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = (p : ℤ) % 8) →
    a ^ p + b ^ p ≠ c ^ 3

/-- Ramified (p, p, 3) over Z with p >= 5 prime, armed with the semistable Frey-Hellegouarch
elliptic curve and full p-th cyclotomic descent. -/
def H3 : Prop :=
  ∀ (p : ℕ) (a b c s t : ℤ), p.Prime → 5 ≤ p → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    IsCoprime a b → (p : ℤ) ∣ a + b → s ≠ 0 → 0 < t → IsCoprime s t →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * c ^ 2 ∧ E.Δ = 6912 * a ^ p * b ^ p ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → p ∣ E.Δ.natAbs.factorization l)) →
    (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t →
    (a + b) * (p : ℤ) = s ^ 3 → a ^ p + b ^ p = (a + b) * ((p : ℤ) * t ^ 3) →
    (a + b) ∣ t ^ 3 - a ^ (p - 1) → (p : ℤ) ^ 2 ∣ t ^ 3 - a ^ (p - 1) →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → 2 * p ∣ q - 1) →
    ((2 : ℤ) ∣ c → (8 : ℤ) ∣ a + b ∧ t % 8 = 1) →
    a ^ p + b ^ p ≠ c ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 p a b c hp hp5 ha hb hc hab heq
  obtain ⟨hE, hdesc⟩ := h1 p a b c hp hp5 ha hb hc hab heq
  rcases hdesc with
    ⟨hnp, s, t, hs0, ht0, hst, hs, ht, htay, hq, h2c⟩ |
    ⟨hpd, s, t, hs0, ht0, hst, hps, hpt, hs, ht, htay, hwief, hq, h2c⟩
  · exact h2 p a b c s t hp hp5 ha hb hc hab hnp hs0 ht0 hst hE hs ht htay hq h2c heq
  · exact h3 p a b c s t hp hp5 ha hb hc hab hpd hs0 ht0 hst hE hps hpt hs ht htay hwief hq h2c heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1
