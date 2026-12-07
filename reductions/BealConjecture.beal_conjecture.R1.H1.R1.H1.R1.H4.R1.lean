import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Remaining Odd-Prime Beal Signatures (R1.H1.R1.H1.R1.H4): Kraus (3,3,p) Frey Curve, (p,p,r) Descent, and Distinct-Exponent Partition

Reduction BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H4.R1 of step
BealConjecture.beal_conjecture.R1.H1.R1.H1.R1.H4.

For all remaining odd-prime Beal signatures `a ^ x + b ^ y = c ^ z` (`x <= y`, excluding
`(p,p,p)`, `(p,p,3)`, and `(3,p,p)`):
* `H1` proves unconditionally:
  1. Full pairwise coprimality `a.Coprime c ∧ b.Coprime c`, exact unique-even parity partition
     among `a, b, c`, and `2 ∣ c → 8 ∣ a + b`.
  2. For `x = 3 ∧ y = 3` (`z >= 5` prime): constructs Kraus's Frey-Hellegouarch elliptic curve
     `E : WeierstrassCurve ℤ` (`Y² = X³ + 3 a b X + (a³ - b³)`) with `E.c₄ = -144 * a * b`,
     `E.Δ = -432 * c ^ (2 * z) ≠ 0`, semistability at every prime `l >= 5`, and Ribet valuation
     divisibility `2 * z ∣ v_l(E.Δ)`.
* `H2` isolates Kraus's `(3, 3, z)` family (`z >= 5` prime) armed with the semistable
  Frey-Hellegouarch curve `E`.
* `H3` isolates the distinct-prime repeated-base family `(p, p, z)` (`5 <= p`, `5 <= z`, `p != z`).
* `H4` isolates the genuinely distinct-base-exponent family `x < y` (`3 <= x < y`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1

/-- Unconditional pairwise coprimality, unique-even parity, mod-8 obstruction, and Kraus
Frey-Hellegouarch elliptic curve for `(3, 3, z)` (`z >= 5` prime). -/
def H1 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x ≤ y →
    a ^ x + b ^ y = c ^ z →
    (a.Coprime c ∧ b.Coprime c) ∧
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) ∧
    (Even c → 8 ∣ a + b) ∧
    (x = 3 → y = 3 → 5 ≤ z →
      ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * (a : ℤ) * b ∧
        E.Δ = -432 * (c : ℤ) ^ (2 * z) ∧
        (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
        (∀ l : ℕ, l.Prime → 5 ≤ l → 2 * z ∣ E.Δ.natAbs.factorization l))

/-- Kraus `(3, 3, z)` family (`z >= 5` prime) armed with the semistable Frey-Hellegouarch curve. -/
def H2 : Prop :=
  ∀ {a b c z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    z.Prime → 5 ≤ z →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * (a : ℤ) * b ∧
      E.Δ = -432 * (c : ℤ) ^ (2 * z) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 2 * z ∣ E.Δ.natAbs.factorization l)) →
    a ^ 3 + b ^ 3 ≠ c ^ z

/-- Distinct-prime `(p, p, z)` family (`p, z >= 5` prime, `p != z`) with parity and mod-8 bounds. -/
def H3 : Prop :=
  ∀ {a b c p z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → z.Prime → 5 ≤ p → 5 ≤ z → p ≠ z →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    a ^ p + b ^ p ≠ c ^ z

/-- Distinct-base-exponent odd-prime family (`3 <= x < y`) with pairwise coprimality and parity. -/
def H4 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b → a.Coprime c → b.Coprime c →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x < y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬b.Coprime 15 ∨ 3 ∣ c) →
    ¬ (y = z ∧ x = 3) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 a b c x y z ha hb hc hab hx2 hy2 hz2 hx hy hz hxy hjas hnot1 hnot2 heq
  obtain ⟨⟨hac, hbc⟩, hpar, hmod8, hkraus⟩ := h1 ha hb hc hab hx2 hy2 hz2 hx hy hz hxy heq
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have hzx : z ≠ x := fun h => hnot1 ⟨rfl, Or.inl h⟩
    have hz3 : z ≠ 3 := fun h => hnot1 ⟨rfl, Or.inr h⟩
    have hz5 : 5 ≤ z := by
      have := hz.two_le
      have hne4 : z ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hz
      omega
    by_cases hx3 : x = 3
    · subst hx3
      exact h2 ha hb hc hab hac hbc hz hz5 hpar hmod8 (hkraus rfl rfl hz5) heq
    · have hx5 : 5 ≤ x := by
        have := hx.two_le
        have hne4 : x ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hx
        omega
      exact h3 ha hb hc hab hac hbc hx hz hx5 hz5 hzx.symm hpar hmod8 heq
  · exact h4 ha hb hc hab hac hbc hx2 hy2 hz2 hx hy hz hlt hjas hnot2 hpar hmod8 heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R1
