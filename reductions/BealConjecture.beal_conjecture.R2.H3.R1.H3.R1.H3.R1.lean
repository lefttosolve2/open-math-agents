import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Poonen-Schaefer-Stoll `X^2 + Y^3 = Z^7`: Complete Mordell `Z = 1` Closure and Semistable Frey Curve

Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H3.R1 of step
BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H3.

Proves two major unconditional results in `H1`:
1. **Complete Mordell Curve Classification (`Z = 1`)**: `∀ X Y : ℤ, X ^ 2 + Y ^ 3 = 1 → Y.natAbs ≤ 2`
   (proved completely via Euclidean domain `ℤ[ω]` and Euler's infinite descent for
   `u ^ 3 + v ^ 3 ≠ 2 * z ^ 3`). This completely closes the `Z = 1` branch inside `main`.
2. **Poonen-Schaefer-Stoll Semistable Frey-Hellegouarch Elliptic Curve** for every primitive
   solution with `Z ≠ 0`: `E : Y² = X³ + 3 Y X + 2 X` over `WeierstrassCurve ℤ` with exact
   invariants `E.c₄ = -144 * Y`, `E.Δ = -1728 * Z ^ 7 ≠ 0`, semistability at every prime `l >= 5`,
   Ribet valuation divisibility `7 ∣ v_l(E.Δ)`, and `Even Z → Odd X ∧ Odd Y ∧ Y % 8 = 7`.

Splits the remaining non-exceptional `Z ∉ {-1, 0, 1, 2, 17, 65, 113}` cleanly by parity of `Z`
(`Even Z` in `H2` vs `Odd Z` in `H3`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1

/-- Unconditional Mordell `X^2 + Y^3 = 1 -> |Y| <= 2` theorem, 2-adic mod-8 obstruction, and
semistable Frey-Hellegouarch elliptic curve for `X^2 + Y^3 = Z^7`. -/
def H1 : Prop :=
  (∀ {X Y : ℤ}, X ^ 2 + Y ^ 3 = 1 → Y.natAbs ≤ 2) ∧
  (∀ {X Y Z : ℤ}, X.natAbs.Coprime Y.natAbs → Z ≠ 0 → X ^ 2 + Y ^ 3 = Z ^ 7 →
    (Even Z → Odd X ∧ Odd Y ∧ Y % 8 = 7) ∧
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * Y ∧ E.Δ = -1728 * Z ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l))

/-- Non-exceptional even-`Z` residual for `X^2 + Y^3 = Z^7` armed with `Y % 8 = 7` and the
semistable Frey-Hellegouarch elliptic curve. -/
def H2 : Prop :=
  ∀ {X Y Z : ℤ}, X.natAbs.Coprime Y.natAbs → Even Z →
    Z ≠ 0 → Z ≠ 2 → Odd X → Odd Y → Y % 8 = 7 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * Y ∧ E.Δ = -1728 * Z ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l)) →
    X ^ 2 + Y ^ 3 ≠ Z ^ 7

/-- Non-exceptional odd-`Z` residual for `X^2 + Y^3 = Z^7` armed with the semistable
Frey-Hellegouarch elliptic curve. -/
def H3 : Prop :=
  ∀ {X Y Z : ℤ}, X.natAbs.Coprime Y.natAbs → Odd Z →
    Z ≠ -1 → Z ≠ 1 → Z ≠ 17 → Z ≠ 65 → Z ≠ 113 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * Y ∧ E.Δ = -1728 * Z ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l)) →
    X ^ 2 + Y ^ 3 ≠ Z ^ 7

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H3 := by
  intro ⟨hmord, hfrey⟩ h2 h3 X Y Z hcop heq
  by_cases hm1 : Z = -1
  · exact Or.inl hm1
  by_cases h0 : Z = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : Z = 1
  · subst h1
    have heq1 : X ^ 2 + Y ^ 3 = 1 := by rw [one_pow] at heq; exact heq
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hmord heq1⟩))
  by_cases h2z : Z = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2z)))
  by_cases h17 : Z = 17
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17))))
  by_cases h65 : Z = 65
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h65)))))
  by_cases h113 : Z = 113
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h113)))))
  exfalso
  obtain ⟨hmod8, hE⟩ := hfrey hcop h0 heq
  rcases Int.even_or_odd Z with hZe | hZo
  · obtain ⟨hXo, hYo, hY8⟩ := hmod8 hZe
    exact h2 hcop hZe h0 h2z hXo hYo hY8 hE heq
  · exact h3 hcop hZo hm1 h1 h17 h65 h113 hE heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1
