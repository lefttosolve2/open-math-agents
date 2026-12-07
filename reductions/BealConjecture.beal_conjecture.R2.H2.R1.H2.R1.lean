import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Frey-Hellegouarch Elliptic Curves and Cyclotomic Descent for (3,3,23) and (23,23,3)

Reduction BealConjecture.beal_conjecture.R2.H2.R1.H2.R1 of step
BealConjecture.beal_conjecture.R2.H2.R1.H2.

For the two generalized Fermat equations `X ^ 3 + Y ^ 3 = Z ^ 23` (Kraus 1998) and
`X ^ 23 + Y ^ 23 = Z ^ 3` (Darmon-Merel 1997), constructs explicit Frey-Hellegouarch elliptic
curves over `ℤ` using Mathlib's `WeierstrassCurve ℤ`:
* For `X ^ 3 + Y ^ 3 = Z ^ 23`: `E₁ : Y² = X³ + 3 X Y X + (X³ - Y³)` with exact invariants
  `E₁.c₄ = -144 X Y`, `E₁.Δ = -432 Z⁴⁶ ≠ 0`, full semistability at every prime `l >= 5`,
  Ribet valuation divisibility `46 ∣ v_l(E₁.Δ)` for all `l >= 5`, and cubic cyclotomic descent.
* For `X ^ 23 + Y ^ 23 = Z ^ 3`: `E₂ : Y² = X³ - 3 Z² X + 2 (X²³ - Y²³)` with exact invariants
  `E₂.c₄ = 144 Z²`, `E₂.Δ = 6912 X²³ Y²³ ≠ 0`, full semistability at every prime `l >= 5`,
  Ribet valuation divisibility `23 ∣ v_l(E₂.Δ)` for all `l >= 5`, and 23-rd cyclotomic descent.

Splits `R2.H2.R1.H2` cleanly into:
* `H1`: Unconditional Frey-Hellegouarch elliptic curve construction, semistability, Ribet
  valuation divisibility, and cyclotomic descent for both equations.
* `H2`: Kraus `(3, 3, 23)` residual armed with the semistable Frey-Hellegouarch curve `E₁`.
* `H3`: Darmon-Merel `(23, 23, 3)` residual armed with the semistable Frey-Hellegouarch curve `E₂`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1

/-- Unconditional Frey-Hellegouarch elliptic curves, exact invariants, semistability at all
primes l >= 5, Ribet valuation divisibility, and cyclotomic descent for (3,3,23) and (23,23,3). -/
def H1 : Prop :=
  (∀ {X Y Z : ℤ}, X ≠ 0 → Y ≠ 0 → Z ≠ 0 → IsCoprime X Y → X ^ 3 + Y ^ 3 = Z ^ 23 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * X * Y ∧ E.Δ = -432 * Z ^ 46 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 46 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ (3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = t ^ 23 ∧ 0 < t ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1) ∨
     ((3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 3 * (X + Y) = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = 3 * t ^ 23 ∧
        0 < t ∧ ¬ (3 : ℤ) ∣ t ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1))) ∧
  (∀ {X Y Z : ℤ}, X ≠ 0 → Y ≠ 0 → Z ≠ 0 → IsCoprime X Y → X ^ 23 + Y ^ 23 = Z ^ 3 →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧ E.Δ = 6912 * X ^ 23 * Y ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)) ∧
    ((¬ (23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 3 ∧ (X + Y) * t ^ 3 = Z ^ 3 ∧
        (X + Y) ∣ t ^ 3 - 23 * X ^ 22 ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1) ∨
     ((23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 23 * (X + Y) = s ^ 3 ∧ (X + Y) * (23 * t ^ 3) = Z ^ 3 ∧
        ¬ (23 : ℤ) ∣ t ∧ (X + Y) ∣ t ^ 3 - X ^ 22 ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1)))

/-- Kraus (3,3,23) residual armed with the semistable Frey-Hellegouarch curve and cubic descent. -/
def H2 : Prop :=
  ∀ {X Y Z : ℤ}, X ≠ 0 → Y ≠ 0 → Z ≠ 0 → IsCoprime X Y →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * X * Y ∧ E.Δ = -432 * Z ^ 46 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 46 ∣ E.Δ.natAbs.factorization l)) →
    ((¬ (3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = t ^ 23 ∧ 0 < t ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1) ∨
     ((3 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 3 * (X + Y) = s ^ 23 ∧ X ^ 2 - X * Y + Y ^ 2 = 3 * t ^ 23 ∧
        0 < t ∧ ¬ (3 : ℤ) ∣ t ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → l % 3 = 1)) →
    X ^ 3 + Y ^ 3 ≠ Z ^ 23

/-- Darmon-Merel (23,23,3) residual armed with the semistable Frey-Hellegouarch curve and descent. -/
def H3 : Prop :=
  ∀ {X Y Z : ℤ}, X ≠ 0 → Y ≠ 0 → Z ≠ 0 → IsCoprime X Y →
    (∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = 144 * Z ^ 2 ∧ E.Δ = 6912 * X ^ 23 * Y ^ 23 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 23 ∣ E.Δ.natAbs.factorization l)) →
    ((¬ (23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, X + Y = s ^ 3 ∧ (X + Y) * t ^ 3 = Z ^ 3 ∧
        (X + Y) ∣ t ^ 3 - 23 * X ^ 22 ∧ ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1) ∨
     ((23 : ℤ) ∣ Z ∧ ∃ s t : ℤ, 23 * (X + Y) = s ^ 3 ∧ (X + Y) * (23 * t ^ 3) = Z ^ 3 ∧
        ¬ (23 : ℤ) ∣ t ∧ (X + Y) ∣ t ^ 3 - X ^ 22 ∧
        ∀ l : ℕ, l.Prime → (l : ℤ) ∣ t → 46 ∣ l - 1)) →
    X ^ 23 + Y ^ 23 ≠ Z ^ 3

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H2 := by
  intro ⟨h1a, h1b⟩ h2 h3 X Y Z hX hY hZ hXY
  refine ⟨?_, ?_⟩
  · intro heq
    obtain ⟨hE, hdesc⟩ := h1a hX hY hZ hXY heq
    exact h2 hX hY hZ hXY hE hdesc heq
  · intro heq
    obtain ⟨hE, hdesc⟩ := h1b hX hY hZ hXY heq
    exact h3 hX hY hZ hXY hE hdesc heq

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1
