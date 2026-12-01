import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the discrete Mellin quadrature certificate for a nonvanishing higher
central derivative after a double zero into three disjoint regimes by the
functional-equation sign `P.ε` and integrality of the `j`-invariant (`E.«j».den = 1`):
H1: even functional-equation sign (`P.ε = 1`, where even orders `j ≥ 2` satisfy
    `1 + P.ε * (-1)^j ≠ 0`) and integral `j`-invariant (`E.«j».den = 1`);
H2: even functional-equation sign (`P.ε = 1`) and non-integral `j`-invariant
    (`E.«j».den ≠ 1`);
H3: non-even functional-equation sign (`P.ε ≠ 1`, in particular `P.ε = -1` where
    odd orders `j ≥ 3` satisfy `1 + P.ε * (-1)^j ≠ 0`). -/

open scoped BigOperators

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2_H2_R1

/-- Discrete Mellin quadrature certificate in the even-sign (`P.ε = 1`),
integral `j`-invariant (`E.«j».den = 1`) regime. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (α : ℝ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
    let a (n : ℕ) := (E.LFunction (n + 1) : ℝ)
    0 < α → HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 = 0 →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ P.Λ = G * L) →
    (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) →
    (∀ t : ℝ, 0 < t → (P.f t).«re» = ∑' n : ℕ, a n * Real.exp (-(α * ((n : ℝ) + 1)) * t)) →
    P.ε = 1 →
    E.«j».den = 1 →
    ∃ j M J D : ℕ, 2 ≤ j ∧ j ≤ Module.finrank ℤ E.Point ∧ 0 < D ∧
      1 + P.ε * (-1 : ℂ) ^ j ≠ 0 ∧
      let h := (D : ℝ)⁻¹
      let t (i : ℕ) := 1 + (i : ℝ) * h
      let B := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
      let q := Real.exp (-α / 2)
      let V (n : ℕ) := ∑ i ∈ Finset.range J,
        h * ((Real.log (t i)) ^ j * Real.exp (-(α * ((n : ℝ) + 1)) * t (i + 1)))
      B * q ^ M / (1 - q) + (∑ n ∈ Finset.range M, |a n|) *
        (2 * h * (Real.log (t J)) ^ j + B * Real.exp (-α * t J / 2)) <
          |∑ n ∈ Finset.range M, a n * V n|

/-- Discrete Mellin quadrature certificate in the even-sign (`P.ε = 1`),
non-integral `j`-invariant (`E.«j».den ≠ 1`) regime. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (α : ℝ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
    let a (n : ℕ) := (E.LFunction (n + 1) : ℝ)
    0 < α → HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 = 0 →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ P.Λ = G * L) →
    (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) →
    (∀ t : ℝ, 0 < t → (P.f t).«re» = ∑' n : ℕ, a n * Real.exp (-(α * ((n : ℝ) + 1)) * t)) →
    P.ε = 1 →
    E.«j».den ≠ 1 →
    ∃ j M J D : ℕ, 2 ≤ j ∧ j ≤ Module.finrank ℤ E.Point ∧ 0 < D ∧
      1 + P.ε * (-1 : ℂ) ^ j ≠ 0 ∧
      let h := (D : ℝ)⁻¹
      let t (i : ℕ) := 1 + (i : ℝ) * h
      let B := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
      let q := Real.exp (-α / 2)
      let V (n : ℕ) := ∑ i ∈ Finset.range J,
        h * ((Real.log (t i)) ^ j * Real.exp (-(α * ((n : ℝ) + 1)) * t (i + 1)))
      B * q ^ M / (1 - q) + (∑ n ∈ Finset.range M, |a n|) *
        (2 * h * (Real.log (t J)) ^ j + B * Real.exp (-α * t J / 2)) <
          |∑ n ∈ Finset.range M, a n * V n|

/-- Discrete Mellin quadrature certificate in the non-even-sign (`P.ε ≠ 1`)
regime. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (α : ℝ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
    let a (n : ℕ) := (E.LFunction (n + 1) : ℝ)
    0 < α → HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 = 0 →
    IsStrongFEPair P → P.k = 2 → P.g = P.f →
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ P.Λ = G * L) →
    (∀ t : ℝ, 0 < t → (P.f t).«im» = 0) →
    (∀ t : ℝ, 0 < t → (P.f t).«re» = ∑' n : ℕ, a n * Real.exp (-(α * ((n : ℝ) + 1)) * t)) →
    P.ε ≠ 1 →
    ∃ j M J D : ℕ, 2 ≤ j ∧ j ≤ Module.finrank ℤ E.Point ∧ 0 < D ∧
      1 + P.ε * (-1 : ℂ) ^ j ≠ 0 ∧
      let h := (D : ℝ)⁻¹
      let t (i : ℕ) := 1 + (i : ℝ) * h
      let B := (j.factorial : ℝ) * (2 / α) ^ (j + 1)
      let q := Real.exp (-α / 2)
      let V (n : ℕ) := ∑ i ∈ Finset.range J,
        h * ((Real.log (t i)) ^ j * Real.exp (-(α * ((n : ℝ) + 1)) * t (i + 1)))
      B * q ^ M / (1 - q) + (∑ n ∈ Finset.range M, |a n|) *
        (2 * h * (Real.log (t J)) ^ j + B * Real.exp (-α * t J / 2)) <
          |∑ n ∈ Finset.range M, a n * V n|

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2.H2 := by
  intro h1 h2 h3 E _ α L P
  dsimp only
  intro hα hL hL0 hL1 hP hk hSelf hG hReal hFourier
  classical
  by_cases hε : P.ε = 1
  · by_cases hj : E.«j».den = 1
    · exact h1 E α L P hα hL hL0 hL1 hP hk hSelf hG hReal hFourier hε hj
    · exact h2 E α L P hα hL hL0 hL1 hP hk hSelf hG hReal hFourier hε hj
  · exact h3 E α L P hα hL hL0 hL1 hP hk hSelf hG hReal hFourier hε

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R2_H2_R1
