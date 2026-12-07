import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Frey-Hellegouarch Curve and Local Obstructions for 2 * (2^(3*t))^23 + Y^23 != Z^3

Reduction BealConjecture.beal_conjecture.R2.H2.R1.H3.R1 of step
BealConjecture.beal_conjecture.R2.H2.R1.H3.

For any hypothetical solution to `2 * (2 ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3` with `0 < t`, `Odd Y`,
`Odd Z`, establishes unconditionally:
1. Full coprimality `IsCoprime Y Z`, plus mod-9 and mod-7 non-divisibility `¬ (3 : ℤ) ∣ Y` and
   `¬ (7 : ℤ) ∣ Y`.
2. Sharp 2-adic congruences `(2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23` and `8 ∣ Z - Y`.
3. Darmon-Merel / Bennett-Skinner Frey-Hellegouarch elliptic curve
   `E : Y² = X³ - 3 Z² X + 2 (2 * (2^(3t))^23 - Y^23)` over `WeierstrassCurve ℤ`, with exact
   invariants `E.c₄ = 144 * Z ^ 2`, `E.Δ = 13824 * ((2 : ℤ) ^ (3 * t) * Y) ^ 23 ≠ 0`, full
   semistability at every prime `l >= 5`, and Ribet valuation divisibility `23 ∣ v_l(E.Δ)`.

Splits the residual cleanly by parity of `t` (`Even t` in `H2` vs `Odd t` in `H3`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1

/-- Unconditional coprimality, mod-7/8/9 obstructions, and semistable Frey-Hellegouarch elliptic
curve for `2 * (2 ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3`. -/
def H1 : Prop :=
  ∀ {Y Z : ℤ} {t : ℕ}, 0 < t → Odd Y → Odd Z → 2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 = Z ^ 3 →
    IsCoprime Y Z ∧ ¬ (3 : ℤ) ∣ Y ∧ ¬ (7 : ℤ) ∣ Y ∧
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 ∧ (8 : ℤ) ∣ Z - Y ∧
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧
      E.Δ = 13824 * ((2 : ℤ) ^ (3 * t) * Y) ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)

/-- Even-`t` residual armed with coprimality, mod-7/8/9 obstructions, and the semistable
Frey-Hellegouarch elliptic curve. -/
def H2 : Prop :=
  ∀ {Y Z : ℤ} {t : ℕ}, 0 < t → Even t → Odd Y → Odd Z →
    IsCoprime Y Z → ¬ (3 : ℤ) ∣ Y → ¬ (7 : ℤ) ∣ Y →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → (8 : ℤ) ∣ Z - Y →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧
      E.Δ = 13824 * ((2 : ℤ) ^ (3 * t) * Y) ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)) →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

/-- Odd-`t` residual armed with coprimality, mod-7/8/9 obstructions, and the semistable
Frey-Hellegouarch elliptic curve. -/
def H3 : Prop :=
  ∀ {Y Z : ℤ} {t : ℕ}, 0 < t → Odd t → Odd Y → Odd Z →
    IsCoprime Y Z → ¬ (3 : ℤ) ∣ Y → ¬ (7 : ℤ) ∣ Y →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → (8 : ℤ) ∣ Z - Y →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧
      E.Δ = 13824 * ((2 : ℤ) ^ (3 * t) * Y) ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)) →
    2 * ((2 : ℤ) ^ (3 * t)) ^ 23 + Y ^ 23 ≠ Z ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 h3 Y Z t ht hY hZ heq
  obtain ⟨hcop, h3Y, h7Y, h2_70, h8, hE⟩ := h1 ht hY hZ heq
  rcases Nat.even_or_odd t with heven | hodd
  · exact h2 ht heven hY hZ hcop h3Y h7Y h2_70 h8 hE heq
  · exact h3 ht hodd hY hZ hcop h3Y h7Y h2_70 h8 hE heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1
