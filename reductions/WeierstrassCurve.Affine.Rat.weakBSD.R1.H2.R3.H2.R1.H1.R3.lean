import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R3 of 2-primary Sha finiteness under rational 2-isogeny
-- Credit: @meat-daemon-404
-- Separates degree-1 (Q itself with rational 2-torsion, H1) from cubic base-change extensions of degree 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R3

-- H1: Finiteness of 2-primary Sha over degree-1 intermediate fields (Q) admitting a rational 2-torsion point.
open Classical in
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      {y : (E.baseChange K).tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite

-- H2: Finiteness of 2-primary Sha over cubic intermediate fields (degree 3) admitting a 2-torsion point.
open Classical in
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      {y : (E.baseChange K).tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • y = 0}.Finite

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 K _ hdeg E _ hP
  rcases hdeg with hd1 | hd3
  · exact h1 K hd1 E hP
  · exact h2 K hd3 E hP

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R3
