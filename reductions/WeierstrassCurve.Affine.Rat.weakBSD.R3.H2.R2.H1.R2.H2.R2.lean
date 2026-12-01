import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the uniform two-power descent quotient bound for non-congruent-number analytic-rank-zero
elliptic curves `E` over `ℚ` into three disjoint arithmetic classes according to rational
two-torsion and integrality of `E.«j»`:
- `H1`: curves possessing a nontrivial rational two-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where two-isogeny descent applies directly;
- `H2`: curves with trivial rational two-torsion and integral `j`-invariant (`E.«j».den = 1`),
  corresponding to potentially good reduction everywhere;
- `H3`: curves with trivial rational two-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  corresponding to potentially multiplicative reduction at some prime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R2

open WeierstrassCurve

/-- Uniform two-power descent quotient bound for non-congruent-number analytic-rank-zero curves
with a nontrivial rational two-torsion point. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

/-- Uniform two-power descent quotient bound for non-congruent-number analytic-rank-zero curves
with trivial rational two-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

/-- Uniform two-power descent quotient bound for non-congruent-number analytic-rank-zero curves
with trivial rational two-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    (¬ ∃ (d : ℕ) (v : VariableChange ℚ), Squarefree d ∧
      E = v • (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ)) →
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ B : ℕ, ∀ n : ℕ,
      Nonempty ((E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).range) ↪ Fin B)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2.H2 := by
  intro h2tor hint hnonint E _ L hfamily hL hord
  classical
  by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h2tor E L hfamily hL hord htor
  · by_cases hj : E.«j».den = 1
    · exact hint E L hfamily hL hord htor hj
    · exact hnonint E L hfamily hL hord htor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R2_H2_R2
