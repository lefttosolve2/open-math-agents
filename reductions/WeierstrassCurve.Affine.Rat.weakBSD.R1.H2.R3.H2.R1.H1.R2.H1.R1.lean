import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the 2-primary Tate-Shafarevich group of the split-2-torsion
model over `L = K ⊔ ℚ⟮w⟯` into three disjoint arithmetic regimes by base-field
degree `[K : ℚ] ∈ {1, 3}` and integrality of `E.«j»`:
- `H1`: rational base field (`Module.finrank ℚ K = 1`) with integral `j`-invariant
  (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: rational base field (`Module.finrank ℚ K = 1`) with non-integral `j`-invariant
  (`E.«j».den ≠ 1`, potentially multiplicative reduction at some finite prime).
- `H3`: cubic base field (`Module.finrank ℚ K = 3`).
-/

open IntermediateField
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H1_R1

/-- Rational base field (`[K : ℚ] = 1`) with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den = 1 →
      ∀ (w : AlgebraicClosure ℚ), w ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
      ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
        L = K ⊔ ℚ⟮w⟯ →
        ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r, s, t} →
          let W : WeierstrassCurve.Affine L := ⟨0, 2 * r - s - t, 0, (s - r) * (t - r), 0⟩
          {y : W.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite

/-- Rational base field (`[K : ℚ] = 1`) with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den ≠ 1 →
      ∀ (w : AlgebraicClosure ℚ), w ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
      ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
        L = K ⊔ ℚ⟮w⟯ →
        ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r, s, t} →
          let W : WeierstrassCurve.Affine L := ⟨0, 2 * r - s - t, 0, (s - r) * (t - r), 0⟩
          {y : W.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite

/-- Cubic base field (`[K : ℚ] = 3`). -/
def H3 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (w : AlgebraicClosure ℚ), w ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
      L = K ⊔ ℚ⟮w⟯ →
      ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r, s, t} →
        let W : WeierstrassCurve.Affine L := ⟨0, 2 * r - s - t, 0, (s - r) * (t - r), 0⟩
        {y : W.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 h3 K _ hdim E _ w hw L _ hL r s t hroots
  classical
  rcases hdim with hdeg1 | hdeg3
  · by_cases hj : E.«j».den = 1
    · exact h1 K hdeg1 E hj w hw L hL r s t hroots
    · exact h2 K hdeg1 E hj w hw L hL r s t hroots
  · exact h3 K hdeg3 E w hw L hL r s t hroots

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H1_R1
