import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2
import Mathlib

/-!
# Descent Exact-Sequence Finiteness Criterion for `Ш(E/K)[2^∞]` (`NumberField.weakBSD.R1.H2.R2.H2.R1`)

We deepen `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H2` (finiteness of the
`2`-primary Tate–Shafarevich subgroup `Ш(E/K)[2^∞]`) via the **algebraic `2`-primary descent
exact-sequence criterion**:

1. **General Abelian-Group `2`-Primary Finiteness Criterion (`H1`)**: for any additive abelian
   group `A`, if
   - its `2`-torsion `{x : A // (2 : ℕ) • x = 0}` is finite, and
   - its `2`-primary torsion has bounded exponent
     (`∃ N : ℕ, ∀ x : A, (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0`),
   then the entire `2`-primary subgroup `{x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}` is finite
   (by induction on `N` via the multiplication-by-`2` map `A[2^(k+1)] → A[2^k]`, whose fibers
   all inject into `A[2]`).
2. **Elliptic `2`-Torsion Finiteness & Bounded-Exponent Core (`H2`)**: reduces finiteness of
   `Ш(E/K)[2^∞]` for every elliptic curve `E` over a number field `K` to:
   - `Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}` (`2`-descent finiteness), and
   - `∃ N : ℕ, ∀ x : E.tateShafarevich, (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0`
     (absence of non-trivial `2`-divisible elements in `Ш(E/K)`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1

/-- Exact-sequence finiteness criterion for the `2`-primary torsion subgroup of an abelian group:
finite `2`-torsion plus bounded `2`-power exponent implies finite `2`-primary torsion. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    Finite {x : A // (2 : ℕ) • x = 0} →
    (∃ N : ℕ, ∀ x : A, (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0) →
    Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}

/-- Core: for every elliptic curve `E` over a number field `K`, the `2`-torsion `Ш(E/K)[2]` is
finite and the `2`-primary subgroup `Ш(E/K)[2^∞]` has bounded exponent. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
    ∃ N : ℕ, ∀ x : E.tateShafarevich,
      (∃ n : ℕ, (2 ^ n : ℕ) • x = 0) → (2 ^ N : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H2 := by
  intro hcrit h2 K _ _ _ E _
  obtain ⟨h2tor, hbdd⟩ := h2 K E
  exact hcrit (↥E.tateShafarevich) h2tor hbdd

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2_H2_R1
