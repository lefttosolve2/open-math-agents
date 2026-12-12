import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1
import Mathlib

/-!
# Kervaire-vs-Signature `mod 4` Decomposition of Even Smooth-Poincaré Dimensions (`smooth_other_cases.R1.H4.R1.H2.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1.H2`
(non-uniqueness of smooth structures on `S^n` for even `n > 200` outside `{72, 144, 168} (mod 192)`)
by separating the two topologically distinct even-dimension regimes:

1. **Exact `mod 4` / `mod 192` Arithmetic Partition (`H1`)**: because `72`, `144`, and `168` are
   all divisible by `8`, every even `n > 200` with `n % 192 ∉ {72, 144, 168}` falls into exactly
   one of two disjoint classes:
   - **(Kervaire-Invariant Regime `n ≡ 2 (mod 4)`)**: `n = 4 * m + 2` with `50 ≤ m` (never hits
     `{72, 144, 168} (mod 192)`);
   - **(Divisible-by-4 Regime `n ≡ 0 (mod 4)`)**: `n = 4 * m` with `51 ≤ m` and
     `m % 48 ∉ {18, 36, 42}` (every odd `m` automatically satisfies this).
2. **Kervaire Regime Core (`H2`)**: `∀ m ≥ 50, ¬ SmoothConjectureFor.{0} (4 * m + 2)`.
3. **Divisible-by-4 Regime Core (`H3`)**: `∀ m ≥ 51, m % 48 ≠ 18 → m % 48 ≠ 36 → m % 48 ≠ 42 → ¬ SmoothConjectureFor.{0} (4 * m)`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1

open PoincareConjecture

/-- Exact `mod 4` / `mod 192` classification of even integers `n > 200` avoiding
`{72, 144, 168} (mod 192)`. -/
def H1 : Prop :=
  (∀ n : ℕ, n > 200 → n % 2 = 0 →
    n % 192 ≠ 72 → n % 192 ≠ 144 → n % 192 ≠ 168 →
    (∃ m : ℕ, 50 ≤ m ∧ n = 4 * m + 2) ∨
    (∃ m : ℕ, 51 ≤ m ∧ n = 4 * m ∧ m % 48 ≠ 18 ∧ m % 48 ≠ 36 ∧ m % 48 ≠ 42)) ∧
  (∀ m : ℕ, (4 * m + 2) % 192 ≠ 72 ∧ (4 * m + 2) % 192 ≠ 144 ∧ (4 * m + 2) % 192 ≠ 168) ∧
  (∀ m : ℕ, m % 2 = 1 → (4 * m) % 192 ≠ 72 ∧ (4 * m) % 192 ≠ 144 ∧ (4 * m) % 192 ≠ 168)

/-- Even Kervaire-type dimensions `n = 4 * m + 2` (`m ≥ 50`, i.e. `n ≥ 202`). -/
def H2 : Prop :=
  ∀ m : ℕ, 50 ≤ m → ¬ SmoothConjectureFor.{0} (4 * m + 2)

/-- Even divisible-by-4 dimensions `n = 4 * m` (`m ≥ 51`) avoiding `m ≡ 18, 36, 42 (mod 48)`. -/
def H3 : Prop :=
  ∀ m : ℕ, 51 ≤ m → m % 48 ≠ 18 → m % 48 ≠ 36 → m % 48 ≠ 42 →
    ¬ SmoothConjectureFor.{0} (4 * m)

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1.H2 := by
  rintro ⟨hpart, _, _⟩ h2 h3 n hn heven h72 h144 h168
  rcases hpart n hn heven h72 h144 h168 with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl, h18, h36, h42⟩
  · exact h2 m hm
  · exact h3 m hm h18 h36 h42

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H4_R1_H2_R1
