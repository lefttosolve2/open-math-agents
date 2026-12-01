import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the Fourier expansion identity along the imaginary axis for weight-two
cusp forms on `Gamma0 N` into three disjoint level regimes:
- `H1`: level `N = 1` (full modular group, where the weight-two cusp space vanishes).
- `H2`: even level `2 ≤ N` with `2 ∣ N` (conductor divisible by `2`).
- `H3`: odd level `2 ≤ N` with `¬ 2 ∣ N` (odd conductor `N ≥ 3`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1_H2_R1

open Complex UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup

/-- Fourier expansion along the imaginary axis for level `N = 1` weight-two cusp forms. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N], N = 1 →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (a : ℕ → ℂ), a 0 = 0 →
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = a n) →
      ∀ y : ℝ, 0 < y →
        (∑' n : ℕ, a n * (Real.«exp» (-(2 * Real.«pi» * n * y)) : ℂ)) =
          f (ofComplex (Complex.I * (y : ℂ)))

/-- Fourier expansion along the imaginary axis for even-level (`2 ≤ N ∧ 2 ∣ N`) weight-two cusp forms. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N ∧ 2 ∣ N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (a : ℕ → ℂ), a 0 = 0 →
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = a n) →
      ∀ y : ℝ, 0 < y →
        (∑' n : ℕ, a n * (Real.«exp» (-(2 * Real.«pi» * n * y)) : ℂ)) =
          f (ofComplex (Complex.I * (y : ℂ)))

/-- Fourier expansion along the imaginary axis for odd-level (`2 ≤ N ∧ ¬ 2 ∣ N`) weight-two cusp forms. -/
def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N ∧ ¬ 2 ∣ N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (a : ℕ → ℂ), a 0 = 0 →
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = a n) →
      ∀ y : ℝ, 0 < y →
        (∑' n : ℕ, a n * (Real.«exp» (-(2 * Real.«pi» * n * y)) : ℂ)) =
          f (ofComplex (Complex.I * (y : ℂ)))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1.H2 := by
  classical
  intro h1 h2 h3 N _ f a ha0 hcoeff y hy
  by_cases hN1 : N = 1
  · exact h1 N hN1 f a ha0 hcoeff y hy
  · have hge : 2 ≤ N := by
      have hne : N ≠ 0 := NeZero.«ne» N
      omega
    by_cases hdiv : 2 ∣ N
    · exact h2 N ⟨hge, hdiv⟩ f a ha0 hcoeff y hy
    · exact h3 N ⟨hge, hdiv⟩ f a ha0 hcoeff y hy

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1_H2_R1
