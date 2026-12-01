import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3
-- Credit: @LiJiaHua1024

/-! Split the recurring finite-sum positive gap at central orders up to the
Mordell-Weil rank into three arithmetic regimes by integrality of the
j-invariant and rational 2-torsion:
H1: integral j-invariant (potentially good reduction at every finite prime,
    covering all CM elliptic curves over ℚ);
H2: non-integral j-invariant (potentially multiplicative reduction at some
    prime) with a nontrivial rational 2-torsion point, admitting rational
    2-isogeny descent;
H3: non-integral j-invariant without nontrivial rational 2-torsion, where
    the 2-division polynomial has no rational root. -/

open Filter
open scoped BigOperators Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3

/-- Recurring finite-sum positive gap for elliptic curves over ℚ with integral j-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

/-- Recurring finite-sum positive gap for curves over ℚ with non-integral j-invariant
and a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

/-- Recurring finite-sum positive gap for curves over ℚ with non-integral j-invariant
and no nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3 := by
  intro h1 h2 h3 E _ hvan
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj hvan
  · by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hj htor hvan
    · exact h3 E hj htor hvan

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3
