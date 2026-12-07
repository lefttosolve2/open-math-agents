import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Poonen-Schaefer-Stoll (2, 3, 5) Odd-Exponent Branch: Semistable Frey-Hellegouarch Curve and Exponent Split

Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H2.R1 of step
BealConjecture.beal_conjecture.R2.H3.R1.H2.R2.H2 (`a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2`).

For any hypothetical solution `a ^ 3 + b ^ 5 = 2 * (2 ^ m) ^ 2` with `1 < a`, `1 < b`, odd coprime
`a, b`, and `a % 8 + b % 8 = 8`, establishes unconditionally:
1. Lower exponent bound `4 ≤ m` and `512 ∣ a ^ 3 + b ^ 5`.
2. Explicit Frey-Hellegouarch elliptic curve `E : Y² = X³ - 6 a X + 8 * 2^m` over
   `WeierstrassCurve ℤ`, with exact invariants `E.c₄ = 288 * a`, `E.Δ = -13824 * b ^ 5 ≠ 0`,
   semistability at every prime `l >= 5`, and Ribet valuation divisibility `5 ∣ v_l(E.Δ)`.

Splits the residual cleanly by parity of `m`: `Even m` (`a^3 + b^5 ≠ 2 * (2^k)^4`) in `H2`,
vs `Odd m` (`a^3 + b^5 ≠ 8 * (2^k)^4`) in `H3`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

/-- Unconditional exponent lower bound, 2-adic divisibility, and semistable Frey-Hellegouarch
elliptic curve for `a ^ 3 + b ^ 5 = 2 * (2 ^ m) ^ 2`. -/
def H1 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → a ^ 3 + b ^ 5 = 2 * (2 ^ m) ^ 2 →
    4 ≤ m ∧ 512 ∣ a ^ 3 + b ^ 5 ∧
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 288 * (a : ℤ) ∧
      E.Δ = -13824 * (b : ℤ) ^ 5 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 5 ∣ E.Δ.natAbs.factorization l)

/-- Even-`m` residual (`a^3 + b^5 ≠ 2 * (2^k)^4`, `2 ≤ k`) armed with the semistable Frey curve. -/
def H2 : Prop :=
  ∀ {a b k : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → 2 ≤ k → 512 ∣ a ^ 3 + b ^ 5 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 288 * (a : ℤ) ∧
      E.Δ = -13824 * (b : ℤ) ^ 5 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 5 ∣ E.Δ.natAbs.factorization l)) →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ k) ^ 4

/-- Odd-`m` residual (`a^3 + b^5 ≠ 8 * (2^k)^4`, `2 ≤ k`) armed with the semistable Frey curve. -/
def H3 : Prop :=
  ∀ {a b k : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → 2 ≤ k → 512 ∣ a ^ 3 + b ^ 5 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 288 * (a : ℤ) ∧
      E.Δ = -13824 * (b : ℤ) ^ 5 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 5 ∣ E.Δ.natAbs.factorization l)) →
    a ^ 3 + b ^ 5 ≠ 8 * (2 ^ k) ^ 4

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 h3 a b m ha hb hao hbo hg hmod8 heq
  obtain ⟨hm4, h512, hE⟩ := h1 ha hb hao hbo hg hmod8 heq
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : 2 * (2 ^ (k + k)) ^ 2 = 2 * (2 ^ k) ^ 4 := by rw [pow_add]; ring
    exact h2 (k := k) ha hb hao hbo hg hmod8 (by omega) h512 hE (by simpa [hpow] using heq)
  · have hpow : 2 * (2 ^ (2 * k + 1)) ^ 2 = 8 * (2 ^ k) ^ 4 := by
      rw [pow_succ, show 2 * k = k + k by ring, pow_add]; ring
    exact h3 (k := k) ha hb hao hbo hg hmod8 (by omega) h512 hE (by simpa [hpow] using heq)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1
