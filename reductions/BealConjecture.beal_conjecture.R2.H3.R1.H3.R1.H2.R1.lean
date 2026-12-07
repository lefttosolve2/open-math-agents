import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Semistable Frey-Hellegouarch Elliptic Curves and Cyclotomic Descent for (3,3,7) and (7,7,3)

Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H2.R1 of step
BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H2.

For the positive-difference specializations of Chen-Siksek `(3,3,7)` (`u^3 = v^3 + w^7`) and
Darmon-Merel `(7,7,3)` (`u^7 = v^7 + w^3`), constructs explicit Frey-Hellegouarch elliptic curves
over `WeierstrassCurve ℤ`:
* For `u ^ 3 = v ^ 3 + w ^ 7`: `E₁ : Y² = X³ - 3 u v X + (u³ + v³)` with exact invariants
  `E₁.c₄ = 144 u v`, `E₁.Δ = -432 w¹⁴ ≠ 0`, full semistability at every prime `l >= 5`,
  Ribet valuation divisibility `14 ∣ v_l(E₁.Δ)`, and cubic cyclotomic descent.
* For `u ^ 7 = v ^ 7 + w ^ 3`: `E₂ : Y² = X³ - 3 w² X + 2 (u⁷ + v⁷)` with exact invariants
  `E₂.c₄ = 144 w²`, `E₂.Δ = -6912 u⁷ v⁷ ≠ 0`, full semistability at every prime `l >= 5`,
  Ribet valuation divisibility `7 ∣ v_l(E₂.Δ)`, and 7-th cyclotomic descent with super-Taylor
  congruence.

Splits cleanly into `H1` (unconditional Frey curves & descent), `H2` (Chen-Siksek `(3,3,7)`),
and `H3` (Darmon-Merel `(7,7,3)`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1

/-- Unconditional semistable Frey-Hellegouarch elliptic curves, Ribet valuation divisibility, and
cyclotomic descent for `u^3 = v^3 + w^7` and `u^7 = v^7 + w^3`. -/
def H1 : Prop :=
  (∀ {u v w : ℕ}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u.Coprime v → u ^ 3 = v ^ 3 + w ^ 7 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (u : ℤ) * v ∧
      E.Δ = -432 * (w : ℤ) ^ 14 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 14 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ 3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = t ^ 7 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1) ∨
     (3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 3 * (u - v) = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = 3 * t ^ 7 ∧
        ¬ 3 ∣ t ∧ ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1))) ∧
  (∀ {u v w : ℕ}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u.Coprime v → u ^ 7 = v ^ 7 + w ^ 3 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (w : ℤ) ^ 2 ∧
      E.Δ = -6912 * (u : ℤ) ^ 7 * (v : ℤ) ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ 7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 3 ∧ (u - v) * t ^ 3 = w ^ 3 ∧
        ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - 7 * (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) ∨
     (7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 7 * (u - v) = s ^ 3 ∧ (u - v) * (7 * t ^ 3) = w ^ 3 ∧
        ¬ 7 ∣ t ∧ ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1)))

/-- Chen-Siksek `(3, 3, 7)` residual armed with the semistable Frey-Hellegouarch curve and cubic descent. -/
def H2 : Prop :=
  ∀ {u v w : ℕ}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u.Coprime v →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (u : ℤ) * v ∧
      E.Δ = -432 * (w : ℤ) ^ 14 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 14 ∣ E.Δ.natAbs.factorization l)) →
    ((¬ 3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = t ^ 7 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1) ∨
     (3 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 3 * (u - v) = s ^ 7 ∧ u ^ 2 + u * v + v ^ 2 = 3 * t ^ 7 ∧
        ¬ 3 ∣ t ∧ ∀ l : ℕ, l.Prime → l ∣ t → l % 3 = 1)) →
    u ^ 3 ≠ v ^ 3 + w ^ 7

/-- Darmon-Merel `(7, 7, 3)` residual armed with the semistable Frey-Hellegouarch curve and descent. -/
def H3 : Prop :=
  ∀ {u v w : ℕ}, u ≠ 0 → v ≠ 0 → w ≠ 0 → u.Coprime v →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * (w : ℤ) ^ 2 ∧
      E.Δ = -6912 * (u : ℤ) ^ 7 * (v : ℤ) ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l)) →
    ((¬ 7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ u - v = s ^ 3 ∧ (u - v) * t ^ 3 = w ^ 3 ∧
        ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - 7 * (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) ∨
     (7 ∣ w ∧ ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ 7 * (u - v) = s ^ 3 ∧ (u - v) * (7 * t ^ 3) = w ^ 3 ∧
        ¬ 7 ∣ t ∧ ((u : ℤ) - v) ∣ (t : ℤ) ^ 3 - (u : ℤ) ^ 6 ∧
        ∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1)) →
    u ^ 7 ≠ v ^ 7 + w ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1.H2 := by
  intro ⟨h1a, h1b⟩ h2 h3 n m u v w hnm hu hv hw huv heq
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hE, hdesc⟩ := h1a hu hv hw huv heq
    exact h2 hu hv hw huv hE hdesc heq
  · obtain ⟨hE, hdesc⟩ := h1b hu hv hw huv heq
    exact h3 hu hv hw huv hE hdesc heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1
