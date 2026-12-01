import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the real-valued Mellin kernel and functional equation for an elliptic curve `E` over `ℚ`
into three disjoint arithmetic regimes determined by the denominator of the `j`-invariant and
rational 2-torsion:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), covering curves with everywhere potentially
  good reduction (including all CM curves).
- `H2`: non-integral `j`-invariant with a rational 2-torsion point
  (`E.«j».den ≠ 1 ∧ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0`), covering curves with potentially
  multiplicative reduction at some prime that admit a rational 2-isogeny.
- `H3`: non-integral `j`-invariant with trivial rational 2-torsion
  (`E.«j».den ≠ 1 ∧ ¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0`), the generic non-integral-`j` regime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R2

/-- Real-valued Mellin kernel and functional equation for elliptic curves over `ℚ` with integral
`j`-invariant (everywhere potentially good reduction). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.«re» → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

/-- Real-valued Mellin kernel and functional equation for elliptic curves over `ℚ` with
non-integral `j`-invariant and a rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.«re» → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

/-- Real-valued Mellin kernel and functional equation for elliptic curves over `ℚ` with
non-integral `j`-invariant and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 → (¬ ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.«re» → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
    · exact h2 E hj ht
    · exact h3 E hj ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R2
