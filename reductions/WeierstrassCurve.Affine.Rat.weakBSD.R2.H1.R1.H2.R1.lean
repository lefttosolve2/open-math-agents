import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the real-valued Mellin kernel existence for rational elliptic curves
by the parity of the Mordell-Weil rank (matching the root-number sign regime
of the Parity Conjecture):
H1: rational elliptic curves of even Mordell-Weil rank (`Even (Module.finrank ℤ E.Point)`),
    corresponding to the even-rank root-number +1 regime;
H2: rational elliptic curves of odd Mordell-Weil rank (`Odd (Module.finrank ℤ E.Point)`),
    corresponding to the odd-rank root-number -1 regime. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1

/-- Real-valued Mellin kernel existence for rational elliptic curves of even Mordell-Weil rank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Even (Module.finrank ℤ E.Point) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.«re» → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

/-- Real-valued Mellin kernel existence for rational elliptic curves of odd Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Odd (Module.finrank ℤ E.Point) →
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.«re» → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.«log» (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H2 := by
  intro h1 h2 E hE
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with heven | hodd
  · exact h1 E heven
  · exact h2 E hodd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1
